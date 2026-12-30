module

public import DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonBijection
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
meta import DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonBijection

/-!
Cover-to-`Skel301Iso` constructors closing obligation flagged by `PartitionTree.SkeletonBijection`:
1. Finite `d = 3` `Skel301` catalog invariant (`all_cyclicDP_skels_wf_ok`, `native_decide`, `45` bundles / `505` skeletons).
2. `canonFaceType301`, antisymmetric `mkOdInt301`, `FaceIso301`, link-coherence & `e1` cut-flag lemmas.
3. Complete `mirror = false` `{clean,cap,excised}Skel301Iso_of_cover` & `skel301{Clean,Cap,Excised}Match_of_cover`.

Module boundary notes (discharged by reflection and downstream alignment):
- `mirror = true` is uninhabited in `CleanSkel301Iso`/`CapSkel301Iso` (`hBndIso` forces constant boundary role)
  and `FaceMatchesSymDesc` (`canonicalEdgeFlux301` lacks mirror swap); reflect `D` via `(x, y) ↦ (x, -y)`.
- `D3{CleanCore,CapGeom,ExcisedGeom}Align` supply pure `d = 3` deep-shell incidence alignment
  (`f = 0, c1 = 0` has `4` distinct catalog entries sharing `canonHShell`).
-/


namespace DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso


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

@[expose] public section

abbrev C30 := RadialStrictVoronoiCover 30 radius
noncomputable abbrev dirE {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} (f : D.Face) :=
  directedEdges (positiveTriangle f)
noncomputable abbrev cPatch (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0) :=
  extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
noncomputable abbrev cRing (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (t : Fin K) : Fin D.m :=
  dihedralShellRing D (hK ▸ shellCount_pos_of_residual D hT)
    (fun s : Fin K => shellRing (cPatch D hT ha0) (s.cast hK.symm)) sh false t
noncomputable abbrev cBOf (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh j : Nat) : Fin D.B :=
  supIdx (cPatch D hT ha0) ((dihedralShellIdx (hK ▸ shellCount_pos_of_residual D hT) sh false
    ⟨j % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩).cast
    ((centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK).symm)
abbrev e1EdgeIdx (B0 : Nat) (w : List Nat) (t r : Nat) : Nat :=
  ((w.take t).sum + r + B0 - aftEdgeCount (w.getD 0 0)) % B0

theorem arr_ne_emp {α : Type*} (a : Array α) : a.isEmpty = false ↔ 0 < a.size := by
  cases a with | mk l => cases l <;> simp [Array.isEmpty]


/-! ### Section 1: Verified Finite `d = 3` `Skel301` Catalog Invariant -/

def checkSkel301D3WF (sk : Skel301) (modeId : Nat) : Bool :=
  let K := sk.K; let Kp := sk.Kp
  let earFu := sk.ears.toList.map fun (r, _) => sk.i2f.getD r 0
  let earFm := sk.ears.toList.map fun (_, fm) => fm
  let earFv := sk.ears.toList.map fun (r, _) => sk.i2f.getD ((r + 1) % Kp) 0
  let hasDDD := sk.dddEdgeNbrs.size == 1
  (modeId == 1 || modeId == 3) && (sk.d == 3) && (4 ≤ K) && (4 ≤ Kp) &&
  (Kp + sk.ears.size == K) && (sk.cSS == sk.ears.size) && (sk.ears.size ≤ 2) &&
  (sk.i2f.size == Kp) && (sk.isTip.size == K) && (sk.hShell.size == K) &&
  (sk.portType.size == K) && (sk.shellAdjDeep.size == K) && (sk.sddEdgeNbrs.size == K) &&
  (sk.dssDeep.size == Kp) && (sk.dssLeftIsSdd.size == Kp) && (sk.dssRightIsSdd.size == Kp) &&
  (sk.dddEdgeNbrs.size ≤ 1) &&
  (if hasDDD then sk.dddEdgeNbrs.getD 0 default == (0, 1, 2, 3, 3, 3) else true) &&
  (List.range Kp).all (fun u =>
    let fu := sk.i2f.getD u 0
    fu < K && (if u + 1 < Kp then fu < sk.i2f.getD (u + 1) 0 else true) &&
    sk.dssDeep.getD u 0 < 3 &&
    (sk.dssLeftIsSdd.getD u false == !(sk.sddEdgeNbrs.getD fu #[]).isEmpty) &&
    (sk.dssRightIsSdd.getD u false == !(sk.sddEdgeNbrs.getD (sk.i2f.getD ((u + 1) % Kp) 0) #[]).isEmpty) &&
    let sddU := sk.sddEdgeNbrs.getD fu #[]; let sadU := sk.shellAdjDeep.getD fu #[]
    let zCur := sk.dssDeep.getD u 0; let zPrev := sk.dssDeep.getD ((u + Kp - 1) % Kp) 0
    sadU.size == sddU.size + 1 &&
    (if sddU.isEmpty then sadU.getD 0 9 == zCur && zPrev == zCur
     else
       (sddU.getD 0 default).2.1 == zPrev && (sddU.getD (sddU.size - 1) default).1 == zCur &&
       (List.range sddU.size).all fun j =>
         let (du, dv, fd, fsv, fsu) := sddU.getD j default
         du < 3 && dv < 3 && du != dv && sadU.contains du && sadU.contains dv &&
         (if hasDDD then (du, dv) == (1, 0) || (du, dv) == (2, 1) || (du, dv) == (0, 2) else true) &&
         (if j + 1 < sddU.size then du == (sddU.getD (j + 1) default).2.1 else true) &&
         fd == (if hasDDD then 1 else 3) && fsv == (if j > 0 then 3 else 2) &&
         fsu == (if j + 1 < sddU.size then 3 else 2))) &&
  sk.ears.toList.all (fun (r, fm) =>
    r < Kp && fm == (sk.i2f.getD r 0 + 1) % K && sk.i2f.getD ((r + 1) % Kp) 0 == (fm + 1) % K) &&
  (match earFm with | [a, b] => a != b | _ => true) &&
  (List.range K).all (fun i =>
    let tip := earFm.contains i
    sk.isTip.getD i false == tip &&
    (if tip then sk.hShell.getD i 0 == 2 && (sk.shellAdjDeep.getD i #[]).isEmpty &&
      (sk.sddEdgeNbrs.getD i #[]).isEmpty && sk.portType.getD i 0 == 0
     else sk.portType.getD i 0 == (sk.sddEdgeNbrs.getD i #[]).size &&
      sk.hShell.getD i 0 == 2 + (sk.shellAdjDeep.getD i #[]).size +
        (if earFu.contains i then 1 else 0) + (if earFv.contains i then 1 else 0))) &&
  ((List.range K).map fun i => (sk.sddEdgeNbrs.getD i #[]).size).sum == (if hasDDD then 3 else 4)

def checkAllCyclicDPSkelsWF : Bool :=
  cyclicDPAllPayloads.toList.all fun p =>
    match p.decode.bind decodeK301FullCert with | none => false | some c => c.skels.toList.all (checkSkel301D3WF · c.modeId)

theorem all_cyclicDP_skels_wf_ok : checkAllCyclicDPSkelsWF = true := by native_decide

theorem checkSkel301D3WF_of_mem_cyclicDP {si skIdx : Nat} (hSi : si < cyclicDPAllPayloads.size)
    {data : Array Int} (hDec : (cyclicDPAllPayloads[si]'hSi).decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert) (hSk : skIdx < cert.skels.size) :
    checkSkel301D3WF (cert.skels[skIdx]'hSk) cert.modeId = true := by
  have hp := (List.all_eq_true.mp all_cyclicDP_skels_wf_ok) _ (Array.getElem_mem_toList hSi)
  simp only [hDec, Option.bind_some, hCert] at hp
  exact List.all_eq_true.mp hp _ (Array.getElem_mem_toList hSk)

structure Skel301D3Props (sk : Skel301) (modeId : Nat) : Prop where
  hm : modeId = 1 ∨ modeId = 3
  hd : sk.d = 3
  hK : 4 ≤ sk.K
  hKp : 4 ≤ sk.Kp
  hKpAdd : sk.Kp + sk.ears.size = sk.K
  hDDDLe : sk.dddEdgeNbrs.size ≤ 1
  hDDD0 : sk.dddEdgeNbrs.size = 1 → sk.dddEdgeNbrs.getD 0 default = (0, 1, 2, 3, 3, 3)
  hSddSum : ((List.range sk.K).map fun i => (sk.sddEdgeNbrs.getD i #[]).size).sum = if sk.dddEdgeNbrs.size = 1 then 3 else 4
  hI2fLt : ∀ u < sk.Kp, sk.i2f.getD u 0 < sk.K
  hI2fMono : ∀ a b, a < b → b < sk.Kp → sk.i2f.getD a 0 < sk.i2f.getD b 0
  hDssLt : ∀ u < sk.Kp, sk.dssDeep.getD u 0 < 3
  hDssL : ∀ u < sk.Kp, sk.dssLeftIsSdd.getD u false = !(sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]).isEmpty
  hDssR : ∀ u < sk.Kp, sk.dssRightIsSdd.getD u false = !(sk.sddEdgeNbrs.getD (sk.i2f.getD ((u + 1) % sk.Kp) 0) #[]).isEmpty
  hSddEmpty : ∀ u < sk.Kp, (sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]).isEmpty = true →
    sk.dssDeep.getD ((u + sk.Kp - 1) % sk.Kp) 0 = sk.dssDeep.getD u 0
  hSddEnds : ∀ u < sk.Kp, (sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]).isEmpty = false →
    let sddU := sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]
    (sddU.getD 0 default).2.1 = sk.dssDeep.getD ((u + sk.Kp - 1) % sk.Kp) 0 ∧
    (sddU.getD (sddU.size - 1) default).1 = sk.dssDeep.getD u 0
  hSddItem : ∀ u < sk.Kp, ∀ j < (sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]).size,
    let sddU := sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]
    let (du, dv, fd, fsv, fsu) := sddU.getD j default
    du < 3 ∧ dv < 3 ∧ du ≠ dv ∧
    (sk.dddEdgeNbrs.size = 1 → (du, dv) = (1, 0) ∨ (du, dv) = (2, 1) ∨ (du, dv) = (0, 2)) ∧
    (j + 1 < sddU.size → du = (sddU.getD (j + 1) default).2.1) ∧
    fd = (if sk.dddEdgeNbrs.size = 1 then 1 else 3) ∧
    fsv = (if j > 0 then 3 else 2) ∧ fsu = (if j + 1 < sddU.size then 3 else 2)
  hEars : ∀ p ∈ sk.ears.toList, p.1 < sk.Kp ∧ p.2 = (sk.i2f.getD p.1 0 + 1) % sk.K ∧ sk.i2f.getD ((p.1 + 1) % sk.Kp) 0 = (p.2 + 1) % sk.K
  hEarFmND : (sk.ears.toList.map (·.2)).Nodup
  hTipSdd : ∀ i < sk.K, (sk.ears.toList.map (·.2)).contains i = true → (sk.sddEdgeNbrs.getD i #[]).isEmpty = true
  hEarNotI2f : ∀ u < sk.Kp, ∀ p ∈ sk.ears.toList, sk.i2f.getD u 0 ≠ p.2
  hI2fSurj : ∀ i < sk.K, (sk.ears.toList.map (·.2)).contains i = false → ∃ u < sk.Kp, sk.i2f.getD u 0 = i

theorem skel301D3Props_of_wf {sk : Skel301} {modeId : Nat} (hWF : checkSkel301D3WF sk modeId = true) : Skel301D3Props sk modeId := by
  unfold checkSkel301D3WF at hWF
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hWF
  rcases hWF with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hd⟩, hK⟩, hKp⟩, hKpAdd⟩, _⟩, hE2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hDDDLe⟩, hDDD0⟩, hKpAll⟩, hEars⟩, hEarND⟩, hKAll⟩, hSddSum⟩
  have hSM u (hu : u + 1 < sk.Kp) : sk.i2f.getD u 0 < sk.i2f.getD (u + 1) 0 := by have h := (hKpAll u (by omega)).1.1.1.1.2; rw [ite_eq_left hu] at h; exact of_decide_eq_true h
  have hMono : ∀ a b, a < b → b < sk.Kp → sk.i2f.getD a 0 < sk.i2f.getD b 0 := fun a b hab hb => by
    induction b with | zero => omega | succ m ih => exact if h : a = m then h ▸ hSM m hb else (ih (by omega) (by omega)).trans (hSM m hb)
  have hInj a b (ha : a < sk.Kp) (hb : b < sk.Kp) (he : sk.i2f.getD a 0 = sk.i2f.getD b 0) : a = b := by
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> [exact Nat.ne_of_lt (hMono _ _ h hb) he; exact Nat.ne_of_gt (hMono _ _ h ha) he]
  have hND : (sk.ears.toList.map (·.2)).Nodup := by
    cases he : sk.ears.toList with | nil => simp | cons a t1 => cases t1 with | nil => simp | cons b t2 => cases t2 with
      | nil => simp [he, bne_iff_ne] at hEarND ⊢; exact hEarND | cons _ _ => have := congrArg List.length he; simp at this; omega
  have hNotI2f u (hu : u < sk.Kp) p (hpE : p ∈ sk.ears.toList) : sk.i2f.getD u 0 ≠ p.2 := by
    obtain ⟨⟨hr, hfm1⟩, hfv2⟩ := hEars p hpE
    have hfuL := (hKpAll p.1 hr).1.1.1.1.1
    have hfmL : p.2 < sk.K := hfm1 ▸ Nat.mod_lt _ (by omega)
    by_cases hw : p.1 + 1 < sk.Kp
    · have := (hKpAll (p.1 + 1) hw).1.1.1.1.1
      rw [Nat.mod_eq_of_lt hw] at hfv2
      have h1 : sk.i2f.getD p.1 0 < p.2 := by
        by_cases c : sk.i2f.getD p.1 0 + 1 < sk.K
        · rw [hfm1, Nat.mod_eq_of_lt c]; omega
        · have h0 : p.2 = 0 := by rw [hfm1, show sk.i2f.getD p.1 0 + 1 = sk.K by omega, Nat.mod_self]
          rw [h0, Nat.mod_eq_of_lt (by omega : 1 < sk.K)] at hfv2
          have := hMono p.1 (p.1 + 1) (by omega) hw; omega
      have h2 : p.2 < sk.i2f.getD (p.1 + 1) 0 := by
        by_cases c : p.2 + 1 < sk.K
        · rw [hfv2, Nat.mod_eq_of_lt c]; omega
        · rw [show p.2 + 1 = sk.K by omega, Nat.mod_self] at hfv2
          have := hMono p.1 (p.1 + 1) (by omega) hw; omega
      by_cases hle : u ≤ p.1
      · have := if he : u = p.1 then he ▸ le_rfl else (hMono u p.1 (by omega) hr).le; omega
      · have := if he : u = p.1 + 1 then he ▸ le_rfl else (hMono (p.1 + 1) u (by omega) hu).le; omega
    · rw [show p.1 + 1 = sk.Kp by omega, Nat.mod_self] at hfv2
      have := if h0 : u = 0 then h0 ▸ le_rfl else (hMono 0 u (by omega) hu).le
      have := if he : u = p.1 then he ▸ le_rfl else (hMono u p.1 (by omega) hr).le
      by_cases c : sk.i2f.getD p.1 0 + 1 < sk.K
      · have : sk.i2f.getD p.1 0 < p.2 := by rw [hfm1, Nat.mod_eq_of_lt c]; omega
        omega
      · have h0 : p.2 = 0 := by rw [hfm1, show sk.i2f.getD p.1 0 + 1 = sk.K by omega, Nat.mod_self]
        rw [h0, Nat.mod_eq_of_lt (by omega : 1 < sk.K)] at hfv2; omega
  have hSurj i (hi : i < sk.K) (hNT : (sk.ears.toList.map (·.2)).contains i = false) : ∃ u < sk.Kp, sk.i2f.getD u 0 = i := by
    let S1 := (Finset.range sk.Kp).image (sk.i2f.getD · 0)
    let S2 := (sk.ears.toList.map (·.2)).toFinset
    have hD : Disjoint S1 S2 := Finset.disjoint_left.mpr fun _ h1 h2 => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨p, hp, hfm⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
      exact hNotI2f u (Finset.mem_range.mp hu) p hp hfm.symm
    have hS : S1 ∪ S2 ⊆ Finset.range sk.K := fun _ hx => by
      rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
        exact Finset.mem_range.mpr (hKpAll u (Finset.mem_range.mp hu)).1.1.1.1.1
      · obtain ⟨p, hp, hfm⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
        rw [← hfm, (hEars p hp).1.2]; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hE := Finset.eq_of_subset_of_card_le hS (by
      rw [Finset.card_union_of_disjoint hD, Finset.card_image_of_injOn (fun a ha b hb he => hInj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) he),
        Finset.card_range, List.toFinset_card_of_nodup hND, List.length_map, Array.length_toList, Finset.card_range]; omega)
    rcases Finset.mem_union.mp (hE.symm ▸ Finset.mem_range.mpr hi) with h1 | h2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1; exact ⟨u, Finset.mem_range.mp hu, rfl⟩
    · exact absurd (List.contains_iff_mem.mpr (List.mem_toFinset.mp h2)) (by rw [hNT]; decide)
  exact {
    hm := hm, hd := hd, hK := hK, hKp := hKp, hKpAdd := hKpAdd, hDDDLe := hDDDLe,
    hDDD0 := fun h1 => by simpa [h1] using hDDD0,
    hSddSum := hSddSum,
    hI2fLt := fun u hu => (hKpAll u hu).1.1.1.1.1, hI2fMono := hMono,
    hDssLt := fun u hu => (hKpAll u hu).1.1.1.2, hDssL := fun u hu => (hKpAll u hu).1.1.2, hDssR := fun u hu => (hKpAll u hu).1.2,
    hSddEmpty := fun u hu he => by have h := (hKpAll u hu).2.2; rw [ite_eq_left he, Bool.and_eq_true] at h; exact beq_iff_eq.mp h.2,
    hSddEnds := fun u hu hne => by have h := (hKpAll u hu).2.2; rw [ite_eq_right (by rw [hne]; decide), Bool.and_eq_true, Bool.and_eq_true] at h; exact ⟨beq_iff_eq.mp h.1.1, beq_iff_eq.mp h.1.2⟩,
    hSddItem := fun u hu j hj => by
      have h := (hKpAll u hu).2.2
      have hne := (arr_ne_emp _).mpr (by omega : 0 < (sk.sddEdgeNbrs.getD (sk.i2f.getD u 0) #[]).size)
      rw [ite_eq_right (by rw [hne]; decide), Bool.and_eq_true] at h
      have hJ := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj)
      dsimp only at hJ ⊢
      simp only [Array.getD, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hJ ⊢
      exact ⟨hJ.1.1.1.1.1.1.1.1.1, hJ.1.1.1.1.1.1.1.1.2, hJ.1.1.1.1.1.1.1.2, fun hD1 => by
        have hc := hJ.1.1.1.1.2; rw [ite_eq_left hD1] at hc; simp only [Bool.or_eq_true, beq_iff_eq] at hc; exact hc.elim (fun h1 => h1.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr),
        fun hlt => by have hc := hJ.1.1.1.2; rw [ite_eq_left hlt] at hc; exact beq_iff_eq.mp hc, hJ.1.1.2, hJ.1.2, hJ.2⟩,
    hEars := fun p hp => let ⟨⟨h1, h2⟩, h3⟩ := hEars p hp; ⟨h1, h2, h3⟩, hEarFmND := hND,
    hTipSdd := fun i hi ht => by
      have h := (hKAll i hi).2; rw [ite_eq_left ht] at h
      simp only [Bool.and_eq_true] at h; exact h.1.2,
    hEarNotI2f := hNotI2f, hI2fSurj := hSurj }

theorem Skel301D3Props.i2fInj {sk : Skel301} {m : Nat} (P3 : Skel301D3Props sk m) {a b : Nat} (ha : a < sk.Kp) (hb : b < sk.Kp) (h : sk.i2f.getD a 0 = sk.i2f.getD b 0) : a = b := by
  by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h1 <;> [exact Nat.ne_of_lt (P3.hI2fMono _ _ h1 hb) h; exact Nat.ne_of_gt (P3.hI2fMono _ _ h1 ha) h]

theorem i2f_succ_of_non_ear {sk : Skel301} {m : Nat} (P3 : Skel301D3Props sk m) {u : Nat} (hu : u < sk.Kp)
    (hnFu : (sk.ears.toList.map fun p => sk.i2f.getD p.1 0).contains (sk.i2f.getD u 0) = false) :
    sk.i2f.getD ((u + 1) % sk.Kp) 0 = (sk.i2f.getD u 0 + 1) % sk.K := by
  have hKPos : 0 < sk.K := by have := P3.hK; omega
  have hfuLt := P3.hI2fLt u hu
  have hNFm : (sk.ears.toList.map (·.2)).contains ((sk.i2f.getD u 0 + 1) % sk.K) = false := Bool.eq_false_iff.mpr fun hm => by
    obtain ⟨p, hpE, hfmE⟩ := List.mem_map.mp (List.contains_iff_mem.mp hm); obtain ⟨hr, hfm1, _⟩ := P3.hEars p hpE
    have hpr : sk.i2f.getD p.1 0 = sk.i2f.getD u 0 := by
      have hp' a (ha : a < sk.K) : ((a + 1) % sk.K + sk.K - 1) % sk.K = a := by
        by_cases c : a + 1 < sk.K <;> [ (rw [Nat.mod_eq_of_lt c, show a + 1 + sk.K - 1 = a + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]) ; (rw [show a + 1 = sk.K by omega, Nat.mod_self, show 0 + sk.K - 1 = sk.K - 1 by omega, Nat.mod_eq_of_lt (by omega : sk.K - 1 < sk.K)]; omega) ]
      have h1 := congrArg (fun x => (x + sk.K - 1) % sk.K) (hfm1.symm.trans hfmE); rwa [hp' _ (P3.hI2fLt p.1 hr), hp' _ hfuLt] at h1
    exact absurd (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p, hpE, hpr⟩)) (by rw [hnFu]; decide)
  obtain ⟨u', hu', hu'E⟩ := P3.hI2fSurj _ (Nat.mod_lt _ hKPos) hNFm
  suffices hU : u' = (u + 1) % sk.Kp by rw [← hU]; exact hu'E
  by_cases c : sk.i2f.getD u 0 + 1 < sk.K
  · rw [Nat.mod_eq_of_lt c] at hu'E
    have hgt : u < u' := by by_contra hle; rcases eq_or_lt_of_le (Nat.le_of_not_gt hle) with rfl | hlt <;> [omega; (have := P3.hI2fMono u' u hlt hu; omega)]
    have he : u' = u + 1 := by by_contra hne; have := P3.hI2fMono u (u + 1) (by omega) (by omega); have := P3.hI2fMono (u + 1) u' (by omega) hu'; omega
    rw [he, Nat.mod_eq_of_lt (he ▸ hu')]
  · rw [show sk.i2f.getD u 0 + 1 = sk.K by omega, Nat.mod_self] at hu'E
    have hu'0 : u' = 0 := by by_contra hne; have := P3.hI2fMono 0 u' (by omega) hu'; omega
    have huL : u + 1 = sk.Kp := by by_contra hne; have := P3.hI2fMono u (u + 1) (by omega) (by omega); have := P3.hI2fLt (u + 1) (by omega); omega
    rw [hu'0, huL, Nat.mod_self]


/-! ### Section 2: Modular, Face-Type, `odInt`, `FaceIso301` & Link Helpers -/

theorem pred_mod_eq {K a : Nat} (hK : 0 < K) : ((a + 1) % K + K - 1) % K = a % K := by
  have := Nat.mod_lt (a + 1) hK; have := Nat.mod_lt a hK
  have hq : (a % K + 1) % K = (a + 1) % K := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  by_cases h0 : (a + 1) % K = 0
  · rw [h0, show 0 + K - 1 = K - 1 by omega, Nat.mod_eq_of_lt (by omega : K - 1 < K)]; rw [h0] at hq
    by_cases c : a % K + 1 < K <;> [rw [Nat.mod_eq_of_lt c] at hq; omega]; omega
  · rw [show (a + 1) % K + K - 1 = ((a + 1) % K - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (a + 1) % K - 1 < K)]
    by_cases c : a % K + 1 < K <;> [rw [Nat.mod_eq_of_lt c] at hq; rw [show a % K + 1 = K by omega, Nat.mod_self] at hq] <;> omega

theorem prev_next_mod {K a : Nat} (hK : 0 < K) (ha : a < K) : ((a + K - 1) % K + 1) % K = a := by
  by_cases h0 : a = 0 <;> [ (subst h0; rw [show 0 + K - 1 = K - 1 by omega, Nat.mod_eq_of_lt (by omega : K - 1 < K), show K - 1 + 1 = K by omega, Nat.mod_self]) ; (rw [show a + K - 1 = (a - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a - 1 < K), show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt ha]) ]

theorem succ_mod_cancel {K a b : Nat} (hK : 0 < K) (ha : a < K) (hb : b < K) (h : (a + 1) % K = (b + 1) % K) : a = b := by
  simpa [pred_mod_eq hK, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg (fun x => (x + K - 1) % K) h

theorem add_mod_sub_cancel {K s q : Nat} (hK : 0 < K) (hq : q < K) : ((s + q) % K + K - s % K) % K = q := by
  have := Nat.mod_lt s hK; rw [Nat.add_mod s q K, Nat.mod_eq_of_lt hq]
  by_cases hlt : s % K + q < K
  · rw [Nat.mod_eq_of_lt hlt, show s % K + q + K - s % K = q + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  · rw [show s % K + q = (s % K + q - K) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : s % K + q - K < K), show s % K + q - K + K - s % K = q by omega, Nat.mod_eq_of_lt hq]

theorem sub_add_mod_cancel {K s q : Nat} (hK : 0 < K) (hq : q < K) : ((q + K - s % K) % K + s % K) % K = q := by
  have := Nat.mod_lt s hK
  by_cases hle : s % K ≤ q
  · rw [show q + K - s % K = (q - s % K) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : q - s % K < K), show q - s % K + s % K = q by omega, Nat.mod_eq_of_lt hq]
  · rw [Nat.mod_eq_of_lt (by omega : q + K - s % K < K), show q + K - s % K + s % K = q + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]

theorem mod_add_sub_eq {K s q : Nat} (hK : 0 < K) (hq : q < K) : (s + (q + K - s % K) % K) % K = q := by
  rw [Nat.add_mod, Nat.mod_mod, Nat.add_comm]; exact sub_add_mod_cancel hK hq

section BasicCover
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem ownerStep_zero_eq (k : Fin D.B) : ownerStep D 0 k = k := by apply Fin.ext; rw [ownerStep_val, Nat.add_zero, Nat.mod_eq_of_lt k.isLt]
theorem owner_next_eq_step (k : Fin D.B) (r : Nat) : D.boundary.next (ownerStep D r k) = ownerStep D (r + 1) k := by
  apply Fin.ext; change ((ownerStep D r k).val + 1) % D.B = _; rw [ownerStep_val, ownerStep_val, Nat.mod_add_mod, Nat.add_assoc]
theorem owner_next_prev (k : Fin D.B) : D.boundary.next (ownerPrev D k) = k := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerNext_ownerPrev D k
theorem boundaryPrev_eq_ownerPrev (k : Fin D.B) : boundaryPrev D k = ownerPrev D k := by
  apply Fin.ext
  have h1 : ((boundaryPrev D k).val + 1) % D.B = k.val := prev_next_mod D.boundary.count_pos k.isLt
  have h2 : ((ownerPrev D k).val + 1) % D.B = k.val := congrArg Fin.val (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerNext_ownerPrev D k)
  exact succ_mod_cancel D.boundary.count_pos (boundaryPrev D k).isLt (ownerPrev D k).isLt (h1.trans h2.symm)
theorem owner_ne_next (k : Fin D.B) : k ≠ D.boundary.next k := fun h => by
  have hv := congrArg Fin.val h; change k.val = (k.val + 1) % D.B at hv; have := k.isLt; have := seven_le_boundary D
  by_cases c : k.val + 1 < D.B <;> [rw [Nat.mod_eq_of_lt c] at hv; rw [show k.val + 1 = D.B by omega, Nat.mod_self] at hv] <;> omega
theorem owner_ne_step2 (k : Fin D.B) : k ≠ ownerStep D 2 k := fun h => by
  have hv := congrArg Fin.val h; rw [ownerStep_val] at hv; have := k.isLt; have := seven_le_boundary D
  by_cases c : k.val + 2 < D.B <;> [rw [Nat.mod_eq_of_lt c] at hv; (rw [show k.val + 2 = (k.val + 2 - D.B) + D.B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val + 2 - D.B < D.B)] at hv)] <;> omega
theorem owner_ne_step3 (k : Fin D.B) : k ≠ ownerStep D 3 k := fun h => by
  have hv := congrArg Fin.val h; rw [ownerStep_val] at hv; have := k.isLt; have := seven_le_boundary D
  by_cases c : k.val + 3 < D.B
  · rw [Nat.mod_eq_of_lt c] at hv; omega
  · rw [show k.val + 3 = (k.val + 3 - D.B) + D.B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val + 3 - D.B < D.B)] at hv; omega

theorem site_not_others {v : Fin D.m} :
    (v ∈ DeepSites D → v ∉ ShellSites D ∧ v ∉ BoundarySites D) ∧ (v ∈ ShellSites D → v ∉ DeepSites D ∧ v ∉ BoundarySites D) ∧ (v ∈ BoundarySites D → v ∉ DeepSites D ∧ v ∉ ShellSites D) :=
  ⟨fun h => ⟨fun s => Finset.disjoint_left.mp (disjoint_shell_deep D) s h, fun b => Finset.disjoint_left.mp (disjoint_boundary_deep D) b h⟩,
   fun h => ⟨fun d => Finset.disjoint_left.mp (disjoint_shell_deep D) h d, fun b => Finset.disjoint_left.mp (disjoint_boundary_shell D) b h⟩,
   fun h => ⟨fun d => Finset.disjoint_left.mp (disjoint_boundary_deep D) h d, fun s => Finset.disjoint_left.mp (disjoint_boundary_shell D) h s⟩⟩

theorem tri_inter_card {α : Type*} [DecidableEq α] (S : Finset α) {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (({a, b, c} : Finset α) ∩ S).card = (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) + (if c ∈ S then 1 else 0) := by
  have st T (x : α) (hx : x ∉ T) : (insert x T ∩ S).card = (if x ∈ S then 1 else 0) + (T ∩ S).card := by
    by_cases hxS : x ∈ S
    · rw [ite_eq_left hxS, show insert x T ∩ S = insert x (T ∩ S) by ext y; simp only [Finset.mem_inter, Finset.mem_insert]; exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun h => Or.inr ⟨h, h2⟩), fun h => h.elim (fun h => ⟨Or.inl h, h ▸ hxS⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩, Finset.card_insert_of_notMem (fun hm => hx (Finset.mem_inter.mp hm).1)]; omega
    · rw [ite_eq_right hxS, show insert x T ∩ S = T ∩ S by ext y; simp only [Finset.mem_inter, Finset.mem_insert]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun h => hxS (h ▸ h2)), h2⟩, fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩]; omega
  change (insert a (insert b {c}) ∩ S).card = _; rw [st _ a (by simp [hab, hac]), st _ b (by simp [hbc]), show ({c} ∩ S : Finset α).card = if c ∈ S then 1 else 0 by by_cases hc : c ∈ S <;> simp [hc]]; omega

theorem canonFaceType301_eq_of_types (f : D.Face) {a b c : Fin D.m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hv : f.val = {a, b, c}) :
    (a ∈ DeepSites D → b ∈ DeepSites D → c ∈ DeepSites D → canonFaceType301 D f = 1) ∧
    (a ∈ ShellSites D → b ∈ DeepSites D → c ∈ DeepSites D → canonFaceType301 D f = 3) ∧
    (a ∈ ShellSites D → b ∈ ShellSites D → c ∈ DeepSites D → canonFaceType301 D f = 2) ∧
    (a ∈ ShellSites D → b ∈ ShellSites D → c ∈ ShellSites D → canonFaceType301 D f = 6) ∧
    (a ∈ ShellSites D → b ∈ BoundarySites D → c ∈ ShellSites D → canonFaceType301 D f = 5) ∧
    (a ∈ ShellSites D → b ∈ BoundarySites D → c ∈ BoundarySites D → canonFaceType301 D f = 4) := by
  have o := @site_not_others n R D
  refine ⟨fun ha hb hc => ?_, fun ha hb hc => ?_, fun ha hb hc => ?_, fun ha hb hc => ?_, fun ha hb hc => ?_, fun ha hb hc => ?_⟩ <;>
    (unfold canonFaceType301; rw [hv, tri_inter_card (DeepSites D) hab hbc hac, tri_inter_card (ShellSites D) hab hbc hac]; simp [ha, hb, hc, (o.1 _).1, (o.2.1 _).1, (o.2.1 _).2, (o.2.2 _).1, (o.2.2 _).2])

theorem posTri_of_dir {f : D.Face} {v0 v1 v2 : Fin D.m} (hDir : dirE f = {(v0, v1), (v1, v2), (v2, v0)}) :
    v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
    (v1, v2) ∈ dirE f ∧ (v2, v0) ∈ dirE f ∧ (v0, v1) ∈ dirE f ∧ f.val = {v0, v1, v2} := by
  have h01m : (v0, v1) ∈ dirE f := by rw [hDir]; simp
  have h12m : (v1, v2) ∈ dirE f := by rw [hDir]; simp
  have h20m : (v2, v0) ∈ dirE f := by rw [hDir]; simp
  obtain ⟨_, _, hv0, hv1, h01, _, _, _⟩ := directed_edge_owners D.normalizedCover f h01m
  obtain ⟨_, _, _, hv2, h12, _, _, _⟩ := directed_edge_owners D.normalizedCover f h12m
  obtain ⟨_, _, _, _, h20, _, _, _⟩ := directed_edge_owners D.normalizedCover f h20m
  exact ⟨h01, h12, h20.symm, hv0, hv1, hv2, h12m, h20m, h01m, (Finset.eq_of_subset_of_card_le
    (fun _ hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (by rw [Finset.card_insert_of_notMem (by simp [h01, h20.symm]), Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton, f.card])).symm⟩

theorem rawEar_all_bnd {kEar : Fin D.B} (hEar : isRawOOOEars D kEar) :
    ∀ v ∈ (boundaryEdgeFace D kEar).val, v ∈ BoundarySites D := by
  have hD1 := boundaryEdgeFace_directedEdges D kEar; have hD2 := boundaryEdgeFace_directedEdges D (boundaryPrev D kEar)
  obtain ⟨_, _, h1, h2, _, _, _, _⟩ := directed_edge_owners D.normalizedCover (boundaryEdgeFace D kEar) (show (D.boundary.owner kEar, D.boundary.owner (D.boundary.next kEar)) ∈ directedEdges (positiveTriangle (boundaryEdgeFace D kEar)) by rw [hD1]; simp)
  obtain ⟨_, _, h3p, _, _, _, _, _⟩ := directed_edge_owners D.normalizedCover (boundaryEdgeFace D (boundaryPrev D kEar)) (show (D.boundary.owner (boundaryPrev D kEar), D.boundary.owner (D.boundary.next (boundaryPrev D kEar))) ∈ directedEdges (positiveTriangle (boundaryEdgeFace D (boundaryPrev D kEar))) by rw [hD2]; simp)
  have h3 : D.boundary.owner (boundaryPrev D kEar) ∈ (boundaryEdgeFace D kEar).val := hEar ▸ h3p
  have hne1 : kEar ≠ D.boundary.next kEar := owner_ne_next D kEar
  have hne2 : boundaryPrev D kEar ≠ kEar := fun h => by
    rw [boundaryPrev_eq_ownerPrev] at h
    have h1 := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerNext_ownerPrev D kEar; rw [h] at h1; exact hne1 h1.symm
  have hne3 : boundaryPrev D kEar ≠ D.boundary.next kEar := fun h => by
    rw [boundaryPrev_eq_ownerPrev] at h
    apply owner_ne_step2 D (ownerPrev D kEar)
    rw [show ownerStep D 2 (ownerPrev D kEar) = D.boundary.next kEar by
      rw [← owner_next_eq_step, ← owner_next_eq_step, ownerStep_zero_eq, DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerNext_ownerPrev]]
    exact h
  have hEq : ({D.boundary.owner (boundaryPrev D kEar), D.boundary.owner kEar, D.boundary.owner (D.boundary.next kEar)} : Finset _) = (boundaryEdgeFace D kEar).val :=
    Finset.eq_of_subset_of_card_le (fun _ hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem (by simp [D.owner_injective.ne hne2, D.owner_injective.ne hne3]), Finset.card_insert_of_notMem (by simp [D.owner_injective.ne hne1]), Finset.card_singleton, (boundaryEdgeFace D kEar).card])
  intro v hv; rw [← hEq] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _

theorem bndPair_eq_imp {f : D.Face} {s1 s2 : Fin D.m} {a1 b1 a2 b2 : Fin D.B} (_hs1 : s1 ∉ BoundarySites D) (hs2 : s2 ∉ BoundarySites D)
    (hv1 : f.val = {s1, D.boundary.owner a1, D.boundary.owner b1}) (hv2 : f.val = {s2, D.boundary.owner a2, D.boundary.owner b2}) :
    (a1 = a2 ∧ b1 = b2) ∨ (a1 = b2 ∧ b1 = a2) := by
  have hMem a (ha : D.boundary.owner a ∈ ({s2, D.boundary.owner a2, D.boundary.owner b2} : Finset _)) : a = a2 ∨ a = b2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with h | h | h
    · exact absurd (h ▸ D.boundary.owner_boundary a) hs2
    · exact Or.inl (D.owner_injective h)
    · exact Or.inr (D.owner_injective h)
  have h1 := hMem a1 (hv2 ▸ hv1.symm ▸ by simp); have h2 := hMem b1 (hv2 ▸ hv1.symm ▸ by simp)
  have hne : a1 ≠ b1 := fun h => by have := congrArg Finset.card hv1; rw [f.card, h, show ({s1, D.boundary.owner b1, D.boundary.owner b1} : Finset _) = {s1, D.boundary.owner b1} by ext; simp] at this; have := Finset.card_le_two (a := s1) (b := D.boundary.owner b1); omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all

theorem opp_face_of_int_edge {f : D.Face} {a b : Fin D.m} (haI : a ∈ D.interiorSites) (he : (a, b) ∈ dirE f) : ∃ fO : D.Face, fO ≠ f ∧ (b, a) ∈ dirE fO := by
  obtain ⟨_, _, haF, hbF, hab, _, _, _⟩ := directed_edge_owners D.normalizedCover f he
  let e : Finset (Fin D.m) := {a, b}
  have heE : e ∈ DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges D.center Finset.univ :=
    Finset.mem_filter.mpr ⟨(edgeOfAdjacent (adjacent_of_face D f hab haF hbF)).property, Finset.subset_univ _⟩
  have hNotB : e ∉ DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs D.center Finset.univ := fun hb => by
    simp only [DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs, full_rim_eq_outer D.boundary D.normalizedCover D.rho_half, DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges, Finset.mem_image, Finset.mem_univ, true_and] at hb
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hb; have hm : a ∈ ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) := hj ▸ by simp [e]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> exact (mem_interiorSites_iff D _).mp haI (D.boundary.owner_boundary _)
  have hInc := full_edge_incidence D.normalizedCover D.rho_half e heE; simp only [hNotB, ↓reduceIte] at hInc
  obtain ⟨fv, hfvM, hfvNe⟩ := Finset.exists_mem_ne (show 1 < _ by rw [hInc]; omega) f.val
  have hfvS := Finset.mem_filter.mp hfvM; let fO : D.Face := ⟨fv, (Finset.mem_filter.mp hfvS.1).1⟩
  have hNe : fO ≠ f := fun h => hfvNe (congrArg Subtype.val h)
  have haO : a ∈ fO.val := hfvS.2 (by simp [e]); have hbO : b ∈ fO.val := hfvS.2 (by simp [e])
  have hAB : (a, b) ∉ dirE fO := fun h => hNe (directed_edge_unique D.normalizedCover fO f (a, b) h he)
  refine ⟨fO, hNe, ?_⟩
  rw [← positiveTriangle_vertices fO] at haO hbO
  simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices, Finset.mem_insert, Finset.mem_singleton] at haO hbO
  simp only [dirE, directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hAB ⊢
  rcases haO with ha | ha | ha <;> rcases hbO with hb | hb | hb <;> simp_all

theorem opp_deep_edge_is_sdd {f : D.Face} {a b : Fin D.m} (haD : a ∈ DeepSites D) (hbD : b ∈ DeepSites D) (he : (a, b) ∈ dirE f) (hNoO : ∀ g : D.Face, g ≠ f → g ∉ dddFaces D) :
    ∃ fO : D.Face, (b, a) ∈ dirE fO ∧ canonFaceType301 D fO = 3 := by
  obtain ⟨fO, hNe, hba⟩ := opp_face_of_int_edge D (DeepSites_subset_interior D haD) he
  obtain ⟨_, _, hbO, haO, hbaNe, _, _, _⟩ := directed_edge_owners D.normalizedCover fO hba
  have hGe2 : 2 ≤ (fO.val ∩ DeepSites D).card := (Finset.card_pair hbaNe.symm).symm ▸ Finset.card_le_card fun _ hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; exact hx.elim (· ▸ Finset.mem_inter.mpr ⟨haO, haD⟩) (· ▸ Finset.mem_inter.mpr ⟨hbO, hbD⟩)
  have hLe3 := (Finset.card_le_card (Finset.inter_subset_left (s₁ := fO.val) (s₂ := DeepSites D))).trans fO.card.le
  have hNot3 : (fO.val ∩ DeepSites D).card ≠ 3 := fun h3 => hNoO fO hNe (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
  have hNd2 : (fO.val ∩ DeepSites D).card = 2 := by omega
  have hRem1 : (fO.val \ DeepSites D).card = 1 := by have := Finset.card_sdiff_add_card_inter fO.val (DeepSites D); rw [fO.card, hNd2] at this; omega
  obtain ⟨s, hsEq⟩ := Finset.card_eq_one.mp hRem1; have hsM := Finset.mem_sdiff.mp (show s ∈ fO.val \ DeepSites D by rw [hsEq]; simp)
  have hsS : s ∈ ShellSites D := (site_trichotomy D s).resolve_left (fun hb => ((mem_DeepSites_iff D a).mp haD).2 s hb (adjacent_of_face D fO (fun h => hsM.2 (h ▸ haD)) haO hsM.1)) |>.resolve_right hsM.2
  have hNs : (fO.val ∩ ShellSites D).card = 1 := by
    have : fO.val ∩ ShellSites D = {s} := by ext x; simp only [Finset.mem_inter, Finset.mem_singleton]; exact ⟨fun ⟨hxF, hxS⟩ => Finset.mem_singleton.mp (hsEq ▸ Finset.mem_sdiff.mpr ⟨hxF, (site_not_others D).2.1 hxS |>.1⟩), fun h => h ▸ ⟨hsM.1, hsS⟩⟩
    rw [this, Finset.card_singleton]
  exact ⟨fO, hba, by simp [canonFaceType301, hNd2, hNs]⟩

def mkOdInt301 (sk : Skel301) (modeId : Nat) (hKPos : 0 < sk.K) (sAt : Fin sk.K → Fin D.m) (zAt : Fin sk.Kp → Fin D.m) (e : Fin D.m × Fin D.m) : Int :=
  ∑ u : Fin sk.Kp, let sn := sAt ⟨sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩
    if e = (sn, zAt u) then (mkSkelMeta301 sk modeId).dssOdR.getD u.val 0 else if e = (zAt u, sn) then -((mkSkelMeta301 sk modeId).dssOdR.getD u.val 0) else 0

theorem mkOdInt301_antisymm (sk : Skel301) (modeId : Nat) (hKPos : 0 < sk.K) (sAt : Fin sk.K → Fin D.m) (zAt : Fin sk.Kp → Fin D.m) (hDisj : ∀ i u, sAt i ≠ zAt u) (e : Fin D.m × Fin D.m) :
    mkOdInt301 D sk modeId hKPos sAt zAt e.swap = -mkOdInt301 D sk modeId hKPos sAt zAt e := by
  unfold mkOdInt301; dsimp only; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
  set sn := sAt ⟨sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩; have hne : (sn, zAt u) ≠ (zAt u, sn) := fun h => hDisj _ u (congrArg Prod.fst h)
  by_cases h1 : e = (sn, zAt u)
  · subst h1; simp [hne.symm]
  · by_cases h2 : e = (zAt u, sn)
    · subst h2; simp [hne.symm]
    · simp [h1, h2, show e.swap ≠ (sn, zAt u) from fun h => h2 (by simpa using congrArg Prod.swap h), show e.swap ≠ (zAt u, sn) from fun h => h1 (by simpa using congrArg Prod.swap h)]

theorem mkOdInt301_zero_of_no_z (sk : Skel301) (modeId : Nat) (hKPos : 0 < sk.K) (sAt : Fin sk.K → Fin D.m) (zAt : Fin sk.Kp → Fin D.m) {a b : Fin D.m} (ha : ∀ u, a ≠ zAt u) (hb : ∀ u, b ≠ zAt u) :
    mkOdInt301 D sk modeId hKPos sAt zAt (a, b) = 0 :=
  Finset.sum_eq_zero fun u _ => by simp [show (a, b) ≠ (_, zAt u) from fun h => hb u (congrArg Prod.snd h), show (a, b) ≠ (zAt u, _) from fun h => ha u (congrArg Prod.fst h)]

theorem mkOdInt301_zero_of_two_z (sk : Skel301) (modeId : Nat) (hKPos : 0 < sk.K) (sAt : Fin sk.K → Fin D.m) (zAt : Fin sk.Kp → Fin D.m) (hsSh : ∀ i, sAt i ∈ ShellSites D) {a b : Fin D.m} (ha : a ∈ DeepSites D) (hb : b ∈ DeepSites D) :
    mkOdInt301 D sk modeId hKPos sAt zAt (a, b) = 0 :=
  Finset.sum_eq_zero fun u _ => by
    dsimp only; rw [ite_eq_right fun h => by have hs := congrArg Prod.fst h; dsimp at hs; exact ((site_not_others D).1 ha).1 (hs ▸ hsSh _), ite_eq_right fun h => by have hs := congrArg Prod.snd h; dsimp at hs; exact ((site_not_others D).1 hb).1 (hs ▸ hsSh _)]

theorem dssOdR_getD_eq (sk : Skel301) (modeId : Nat) {u : Nat} (hu : u < sk.Kp) : (mkSkelMeta301 sk modeId).dssOdR.getD u 0 = if sk.dssRightIsSdd.getD u false then 0 else (if sk.portType.getD (sk.i2f.getD u 0) 0 ≥ 1 then 1 else 0) - (if sk.portType.getD (sk.i2f.getD ((u + 2) % sk.Kp) 0) 0 ≥ 1 then 1 else 0) := by
  have := Nat.mod_lt (u + 2) (by omega : 0 < sk.Kp); unfold mkSkelMeta301; simp [Array.getD, hu, this]
theorem dssOdL_getD_eq (sk : Skel301) (modeId : Nat) {u : Nat} (hu : u < sk.Kp) : (mkSkelMeta301 sk modeId).dssOdL.getD u 0 = if sk.dssLeftIsSdd.getD u false then 0 else (if sk.portType.getD (sk.i2f.getD ((u + 1) % sk.Kp) 0) 0 ≥ 1 then 1 else 0) - (if sk.portType.getD (sk.i2f.getD ((u + sk.Kp - 1) % sk.Kp) 0) 0 ≥ 1 then 1 else 0) := by
  have h1 := Nat.mod_lt (u + 1) (by omega : 0 < sk.Kp); have h2 := Nat.mod_lt (u + sk.Kp - 1) (by omega : 0 < sk.Kp); unfold mkSkelMeta301; simp [Array.getD, hu, h1, h2]

theorem mkOdInt301_zero_of_sdd (sk : Skel301) (modeId : Nat) (P3 : Skel301D3Props sk modeId) (sAt : Fin sk.K → Fin D.m) (hsInj : Function.Injective sAt) (zAt : Fin sk.Kp → Fin D.m) (hDisj : ∀ i u, sAt i ≠ zAt u) {i : Fin sk.K} (hNE : (sk.sddEdgeNbrs.getD i.val #[]).isEmpty = false) {a b : Fin D.m} (hT : a = sAt i ∨ b = sAt i) :
    mkOdInt301 D sk modeId (by have := P3.hK; omega) sAt zAt (a, b) = 0 := by
  have hKPos : 0 < sk.K := by have := P3.hK; omega
  have hKpPos : 0 < sk.Kp := by have := P3.hKp; omega
  refine Finset.sum_eq_zero fun v _ => ?_; dsimp only
  have hR (hsEq : sAt ⟨sk.i2f.getD ((v.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩ = sAt i) : (mkSkelMeta301 sk modeId).dssOdR.getD v.val 0 = 0 := by
    have hv := congrArg Fin.val (hsInj hsEq); dsimp at hv; rw [Nat.mod_eq_of_lt (P3.hI2fLt _ (Nat.mod_lt _ hKpPos))] at hv; rw [dssOdR_getD_eq sk modeId v.isLt, P3.hDssR v.val v.isLt, hv, hNE]; simp
  split_ifs with h1 h2
  · exact hR (hT.elim (fun ha => (congrArg Prod.fst h1).symm.trans ha) (fun hb => absurd (hb.symm.trans (congrArg Prod.snd h1)) (hDisj i v)))
  · exact neg_eq_zero.mpr (hR (hT.elim (fun ha => absurd (ha.symm.trans (congrArg Prod.fst h2)) (hDisj i v)) (fun hb => (congrArg Prod.snd h2).symm.trans hb)))
  · rfl

theorem mkOdInt301_dss_vals (sk : Skel301) (modeId : Nat) (P3 : Skel301D3Props sk modeId) (sAt : Fin sk.K → Fin D.m) (hsInj : Function.Injective sAt) (zAt : Fin sk.Kp → Fin D.m) (hDisj : ∀ i u, sAt i ≠ zAt u)
    (hZAdj : ∀ u : Fin sk.Kp, sk.dssLeftIsSdd.getD u.val false = false → zAt u = zAt ⟨(u.val + sk.Kp - 1) % sk.Kp, Nat.mod_lt _ (by have := P3.hKp; omega)⟩) (u : Fin sk.Kp) :
    let hKPos : 0 < sk.K := by have := P3.hK; omega
    mkOdInt301 D sk modeId hKPos sAt zAt (sAt ⟨sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩, zAt u) = (mkSkelMeta301 sk modeId).dssOdR.getD u.val 0 ∧
    mkOdInt301 D sk modeId hKPos sAt zAt (zAt u, sAt ⟨sk.i2f.getD u.val 0 % sk.K, Nat.mod_lt _ hKPos⟩) = (mkSkelMeta301 sk modeId).dssOdL.getD u.val 0 := by
  have hKPos : 0 < sk.K := by have := P3.hK; omega
  have hKpPos : 0 < sk.Kp := by have := P3.hKp; omega
  have hSnInj (v1 v2 : Fin sk.Kp) (h : sAt ⟨sk.i2f.getD ((v1.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩ = sAt ⟨sk.i2f.getD ((v2.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩) : v1 = v2 := by
    have hv := congrArg Fin.val (hsInj h); dsimp at hv; rw [Nat.mod_eq_of_lt (P3.hI2fLt _ (Nat.mod_lt _ hKpPos)), Nat.mod_eq_of_lt (P3.hI2fLt _ (Nat.mod_lt _ hKpPos))] at hv
    exact Fin.ext (succ_mod_cancel hKpPos v1.isLt v2.isLt (P3.i2fInj (Nat.mod_lt _ hKpPos) (Nat.mod_lt _ hKpPos) hv))
  constructor
  · unfold mkOdInt301; dsimp only; rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; rw [ite_eq_right (fun h => hvu (hSnInj u v (congrArg Prod.fst h)).symm), ite_eq_right (fun h => hDisj _ v (congrArg Prod.fst h))]
    · exact fun h => (h (Finset.mem_univ u)).elim
  let uP : Fin sk.Kp := ⟨(u.val + sk.Kp - 1) % sk.Kp, Nat.mod_lt _ hKpPos⟩
  have hPN : (uP.val + 1) % sk.Kp = u.val := prev_next_mod hKpPos u.isLt
  have hLR : sk.dssLeftIsSdd.getD u.val false = sk.dssRightIsSdd.getD uP.val false := by rw [P3.hDssL u.val u.isLt, P3.hDssR uP.val uP.isLt, hPN]
  unfold mkOdInt301; dsimp only; rw [Finset.sum_eq_single uP]
  · rw [ite_eq_right (fun h => hDisj _ u (congrArg Prod.fst h).symm)]
    cases hL : sk.dssLeftIsSdd.getD u.val false with
    | true => rw [dssOdR_getD_eq sk modeId uP.isLt, dssOdL_getD_eq sk modeId u.isLt, hL, hLR.symm.trans hL]; simp only [↓reduceIte]; split_ifs <;> simp
    | false =>
      have h2 : (zAt u, sAt ⟨sk.i2f.getD u.val 0 % sk.K, Nat.mod_lt _ hKPos⟩) = (zAt uP, sAt ⟨sk.i2f.getD ((uP.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩) := Prod.ext (hZAdj u hL) (congrArg (fun x => sAt ⟨sk.i2f.getD x 0 % sk.K, Nat.mod_lt _ hKPos⟩) hPN.symm)
      have hP2 : (uP.val + 2) % sk.Kp = (u.val + 1) % sk.Kp := by rw [show uP.val + 2 = (uP.val + 1) + 1 by omega]; simp [Nat.add_mod, hPN]
      rw [ite_eq_left h2, dssOdR_getD_eq sk modeId uP.isLt, dssOdL_getD_eq sk modeId u.isLt, hL, hLR.symm.trans hL]; simp only [Bool.false_eq_true, ↓reduceIte, hP2]; ring
  · intro v _ hvu; rw [ite_eq_right (fun h => hDisj _ u (congrArg Prod.fst h).symm), ite_eq_right (fun h => by have hv := congrArg Fin.val (hsInj (congrArg Prod.snd h)); dsimp at hv; rw [Nat.mod_eq_of_lt (P3.hI2fLt u.val u.isLt), Nat.mod_eq_of_lt (P3.hI2fLt _ (Nat.mod_lt _ hKpPos))] at hv; exact hvu (Fin.ext (succ_mod_cancel hKpPos v.isLt uP.isLt ((P3.i2fInj u.isLt (Nat.mod_lt _ hKpPos) hv).symm.trans hPN.symm))))]
  · exact fun h => (h (Finset.mem_univ uP)).elim

theorem faceIso301_of_int (vRole : Fin D.m → V301) (odInt : Fin D.m × Fin D.m → Int) (wiB wjB : Fin D.B → Int) (cutOpt : Option (Fin D.B × Int × Int))
    {f f0 f1 f2 : D.Face} {d : SymFaceDesc} {v0 v1 v2 : Fin D.m} (hDir : dirE f = {(v0, v1), (v1, v2), (v2, v0)})
    (hD0 : (v2, v1) ∈ dirE f0) (hD1 : (v0, v2) ∈ dirE f1) (hD2 : (v1, v0) ∈ dirE f2)
    (hI0 : v1 ∈ D.interiorSites ∨ v2 ∈ D.interiorSites) (hI1 : v2 ∈ D.interiorSites ∨ v0 ∈ D.interiorSites) (hI2 : v0 ∈ D.interiorSites ∨ v1 ∈ D.interiorSites)
    (hr0 : vRole v0 = d.v0) (hr1 : vRole v1 = d.v1) (hr2 : vRole v2 = d.v2)
    (hFtS : canonFaceType301 D f = d.ft0S ∧ canonFaceType301 D f = d.ft1S ∧ canonFaceType301 D f = d.ft2S)
    (hFtO : canonFaceType301 D f0 = d.ft0O ∧ canonFaceType301 D f1 = d.ft1O ∧ canonFaceType301 D f2 = d.ft2O)
    (hE : (d.e0u = d.v1 ∧ d.e0v = d.v2) ∧ (d.e1u = d.v2 ∧ d.e1v = d.v0) ∧ (d.e2u = d.v0 ∧ d.e2v = d.v1))
    (hOd : odInt (v1, v2) = d.od0 ∧ odInt (v2, v0) = d.od1 ∧ odInt (v0, v1) = d.od2) (hC0 : d.isCut0 = false ∧ d.w0i = 0 ∧ d.w0j = 0) :
    FaceIso301 D vRole odInt wiB wjB cutOpt f d := by
  obtain ⟨h01, h12, h02, hv0, hv1, hv2, he0, he1, he2, _⟩ := posTri_of_dir D hDir
  exact ⟨v0, v1, v2, h01, h12, h02, hv0, hv1, hv2, he0, he1, he2, hr0, hr1, hr2,
    .interior f f0 hI0 he0 hD0 hFtS.1 hFtO.1 (hr1.trans hE.1.1.symm) (hr2.trans hE.1.2.symm) hOd.1 hC0.1 hC0.2.1 hC0.2.2,
    .interior f f1 hI1 he1 hD1 hFtS.2.1 hFtO.2.1 (hr2.trans hE.2.1.1.symm) (hr0.trans hE.2.1.2.symm) hOd.2.1 rfl rfl rfl,
    .interior f f2 hI2 he2 hD2 hFtS.2.2 hFtO.2.2 (hr0.trans hE.2.2.1.symm) (hr1.trans hE.2.2.2.symm) hOd.2.2 rfl rfl rfl⟩

theorem faceIso301_of_bnd (vRole : Fin D.m → V301) (odInt : Fin D.m × Fin D.m → Int) (wiB wjB : Fin D.B → Int) (cutOpt : Option (Fin D.B × Int × Int))
    {f f1 f2 : D.Face} {d : SymFaceDesc} {s : Fin D.m} {k : Fin D.B} (hsS : s ∈ ShellSites D)
    (hDir : dirE f = {(s, D.boundary.owner k), (D.boundary.owner k, D.boundary.owner (D.boundary.next k)), (D.boundary.owner (D.boundary.next k), s)})
    (hD1 : (s, D.boundary.owner (D.boundary.next k)) ∈ dirE f1) (hD2 : (D.boundary.owner k, s) ∈ dirE f2)
    (hr0 : vRole s = d.v0) (hr1 : vRole (D.boundary.owner k) = d.v1) (hr2 : vRole (D.boundary.owner (D.boundary.next k)) = d.v2)
    (hFtO : canonFaceType301 D f1 = d.ft1O ∧ canonFaceType301 D f2 = d.ft2O) (hFtS : d.ft0S = 4 ∧ d.ft0O = 0 ∧ d.ft1S = 4 ∧ d.ft2S = 4)
    (hE : (d.e0u = d.v1 ∧ d.e0v = d.v2) ∧ (d.e1u = d.v2 ∧ d.e1v = d.v0) ∧ (d.e2u = d.v0 ∧ d.e2v = d.v1))
    (hOd : d.od0 = 0 ∧ d.od1 = 0 ∧ d.od2 = 0) (hB0 : d.isCut0 = false ∧ d.w0i = wiB k ∧ d.w0j = wjB k)
    (hO1 : odInt (D.boundary.owner (D.boundary.next k), s) = 0) (hO2 : odInt (s, D.boundary.owner k) = 0) :
    FaceIso301 D vRole odInt wiB wjB cutOpt f d := by
  obtain ⟨h01, h12, h02, hv0, hv1, hv2, he0, he1, he2, hfv⟩ := posTri_of_dir D hDir
  have hf4 := (canonFaceType301_eq_of_types D f h01 h12 h02 hfv).2.2.2.2.2 hsS (D.boundary.owner_boundary k) (D.boundary.owner_boundary _)
  exact ⟨s, D.boundary.owner k, D.boundary.owner (D.boundary.next k), h01, h12, h02, hv0, hv1, hv2, he0, he1, he2, hr0, hr1, hr2,
    .bndFwd k rfl hFtS.1 hFtS.2.1 (hr1.trans hE.1.1.symm) (hr2.trans hE.1.2.symm) hOd.1 hB0.1 hB0.2.1 hB0.2.2,
    .interior f f1 (Or.inr (ShellSites_subset_interior D hsS)) he1 hD1 (hf4.trans hFtS.2.2.1.symm) hFtO.1 (hr2.trans hE.2.1.1.symm) (hr0.trans hE.2.1.2.symm) (hO1.trans hOd.2.1.symm) rfl rfl rfl,
    .interior f f2 (Or.inl (ShellSites_subset_interior D hsS)) he2 hD2 (hf4.trans hFtS.2.2.2.symm) hFtO.2 (hr0.trans hE.2.2.1.symm) (hr1.trans hE.2.2.2.symm) (hO2.trans hOd.2.2.symm) rfl rfl rfl⟩

theorem faceIso301_of_cut (vRole : Fin D.m → V301) (odInt : Fin D.m × Fin D.m → Int) (wiB wjB : Fin D.B → Int) (kEar : Fin D.B) (wiC wjC : Int)
    {f f1 f2 : D.Face} {d : SymFaceDesc} {s : Fin D.m} (hsS : s ∈ ShellSites D)
    (hDir : dirE f = {(s, D.boundary.owner (ownerPrev D kEar)), (D.boundary.owner (ownerPrev D kEar), D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))), (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)), s)})
    (hD1 : (s, D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) ∈ dirE f1) (hD2 : (D.boundary.owner (ownerPrev D kEar), s) ∈ dirE f2)
    (hr0 : vRole s = d.v0) (hr1 : vRole (D.boundary.owner (ownerPrev D kEar)) = d.v1) (hr2 : vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) = d.v2)
    (hFtO : canonFaceType301 D f1 = d.ft1O ∧ canonFaceType301 D f2 = d.ft2O) (hFtS : d.ft0S = 4 ∧ d.ft0O = 0 ∧ d.ft1S = 4 ∧ d.ft2S = 4)
    (hE : (d.e0u = d.v1 ∧ d.e0v = d.v2) ∧ (d.e1u = d.v2 ∧ d.e1v = d.v0) ∧ (d.e2u = d.v0 ∧ d.e2v = d.v1))
    (hOd : d.od0 = 0 ∧ d.od1 = 0 ∧ d.od2 = 0) (hC0 : d.isCut0 = true ∧ d.w0i = wiC ∧ d.w0j = wjC)
    (hO1 : odInt (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)), s) = 0) (hO2 : odInt (s, D.boundary.owner (ownerPrev D kEar)) = 0) :
    FaceIso301 D vRole odInt wiB wjB (some (kEar, wiC, wjC)) f d := by
  obtain ⟨h01, h12, h02, hv0, hv1, hv2, he0, he1, he2, hfv⟩ := posTri_of_dir D hDir
  have hf4 := (canonFaceType301_eq_of_types D f h01 h12 h02 hfv).2.2.2.2.2 hsS (D.boundary.owner_boundary _) (D.boundary.owner_boundary _)
  exact ⟨s, D.boundary.owner (ownerPrev D kEar), D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)), h01, h12, h02, hv0, hv1, hv2, he0, he1, he2, hr0, hr1, hr2,
    .cutFwd kEar wiC wjC rfl rfl hFtS.1 hFtS.2.1 (hr1.trans hE.1.1.symm) (hr2.trans hE.1.2.symm) hOd.1 hC0.1 hC0.2.1 hC0.2.2,
    .interior f f1 (Or.inr (ShellSites_subset_interior D hsS)) he1 hD1 (hf4.trans hFtS.2.2.1.symm) hFtO.1 (hr2.trans hE.2.1.1.symm) (hr0.trans hE.2.1.2.symm) (hO1.trans hOd.2.1.symm) rfl rfl rfl,
    .interior f f2 (Or.inl (ShellSites_subset_interior D hsS)) he2 hD2 (hf4.trans hFtS.2.2.2.symm) hFtO.2 (hr0.trans hE.2.2.1.symm) (hr1.trans hE.2.2.2.symm) (hO2.trans hOd.2.2.symm) rfl rfl rfl⟩

noncomputable def mkVRole301 (rD rS : Fin D.m → V301) (rB : Fin D.B → V301) (v : Fin D.m) : V301 :=
  if v ∈ DeepSites D then rD v else if v ∈ ShellSites D then rS v else if hB : ∃ k : Fin D.B, D.boundary.owner k = v then rB (Classical.choose hB) else default
theorem mkVRole301_deep (rD rS : Fin D.m → V301) (rB : Fin D.B → V301) {v : Fin D.m} (hv : v ∈ DeepSites D) : mkVRole301 D rD rS rB v = rD v := by simp [mkVRole301, hv]
theorem mkVRole301_shell (rD rS : Fin D.m → V301) (rB : Fin D.B → V301) {v : Fin D.m} (hv : v ∈ ShellSites D) : mkVRole301 D rD rS rB v = rS v := by simp [mkVRole301, (site_not_others D).2.1 hv |>.1, hv]
theorem mkVRole301_bnd (rD rS : Fin D.m → V301) (rB : Fin D.B → V301) (k : Fin D.B) : mkVRole301 D rD rS rB (D.boundary.owner k) = rB k := by
  have hB := D.boundary.owner_boundary k; have hE : ∃ j, D.boundary.owner j = D.boundary.owner k := ⟨k, rfl⟩
  simp only [mkVRole301, (site_not_others D).2.2 hB |>.1, (site_not_others D).2.2 hB |>.2, ↓reduceIte, dite_eq_left hE]
  exact congrArg rB (D.owner_injective (Classical.choose_spec hE))

end BasicCover

theorem linkORB_eq_next_of_zero (meta_ : SkelMeta301) {iPrev iCur : Nat} {sp sc sn : K301LocalState} {cP cC cN : Bool} {p1 p2 : Int} {hP hC : Bool}
    (h1 : k301ValidStep sp sc = true) (hsc0 : sc.1 = 0) : linkORB301 meta_ iPrev sp sc cP cC p1 hP = linkORB301 meta_ iCur sc sn cC cN p2 hC := by
  unfold linkORB301; simp only [show (sc.1 == 0) = true from beq_iff_eq.mpr hsc0, ↓reduceIte]
  by_cases hp0 : sp.1 = 0
  · rcases sp with ⟨gp, tp⟩; rcases sc with ⟨gc, tc⟩; dsimp only at hp0 hsc0; subst hp0; subst hsc0; simp [show tc = tp by unfold k301ValidStep at h1; simpa [beq_iff_eq] using h1]
  · simp [beq_false_of_ne hp0]

theorem linkRunDescs_getD (psiMode : Nat) (desc : List (V301 × V301 × V301 × Nat × Nat)) (moves : List (Bool × Int × Int)) (cv : List Int) {q : Nat} (hq1 : q < desc.length) (hq2 : q < moves.length) :
    let ((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)) := (desc[q]'hq1, moves[q]'hq2)
    let oak := oWithCut301 psiMode oaB (cv.getD q 0); let obk := oWithCut301 psiMode obB (cv.getD (q + 1) 0)
    (linkRunDescs psiMode desc moves cv).1.getD q default = ⟨vsk, oak, obk, 4, 0, oak, obk, 0, ic, wi, wj, 4, ftr, obk, vsk, 0, 4, ftl, vsk, oak, 0⟩ ∧
    (linkRunDescs psiMode desc moves cv).2.getD q default = ⟨oak, obk, ic, wi, wj⟩ := by
  have hql : q < (desc.zip moves).length := by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hq1, hq2⟩
  constructor <;> simp only [linkRunDescs, List.getD, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hql, List.getElem_zip, Option.map_some, Option.getD_some, zero_add, List.get_eq_getElem]

theorem linkBefDesc_len (meta_ : SkelMeta301) (gM iP iC : Nat) (vsi : V301) (sc : Nat × Nat) (oRB : V301) (cP cC : Bool) (oL cS : Int) (hP hC : Bool) :
    (linkBefDesc301 meta_ gM iP iC vsi sc oRB cP cC oL cS hP hC).length = befEdgeCount sc.1 := by
  unfold linkBefDesc301 befEdgeCount; by_cases h1 : sc.1 = 1
  · simp [h1]
  · by_cases h2 : 2 ≤ sc.1
    · simp [beq_false_of_ne h1, h2]; omega
    · simp [show sc.1 = 0 by omega]

theorem linkAftDesc_len (meta_ : SkelMeta301) (iN : Nat) (vsn : V301) (sn : Nat × Nat) (oRB : V301) (cN : Bool) (cS : Int) (hN : Bool) :
    (linkAftDesc301 meta_ iN vsn sn oRB cN cS hN).length = aftEdgeCount sn.1 := by
  unfold linkAftDesc301 aftEdgeCount; by_cases h2 : 2 ≤ sn.1
  · simp [h2]
  · simp [h2]

theorem e1Move_find_eq (B0 cutPos e : Nat) (hB3 : 3 ≤ B0) (hCut : cutPos < B0) (he : e < B0) :
    let m := e1MoveAt B0 cutPos e
    (psiMoves301 3 (decide (cutPos < e)) (e1ProxAt B0 cutPos e)).find? (fun x => x.1 == m.isCut && x.2.1 == m.wi && x.2.2.1 == m.wj) =
      some (m.isCut, m.wi, m.wj, decide (cutPos < e + 1), e1ProxAt B0 cutPos (e + 1)) := by
  intro m; have hNext : m.next = e1PhaseAt B0 cutPos (e + 1) := by dsimp [m]; unfold e1MoveAt; split_ifs <;> rfl
  have h2 : e1ProxAt B0 cutPos e = 0 ∨ e1ProxAt B0 cutPos e = 1 ∨ e1ProxAt B0 cutPos e = 2 := by unfold e1ProxAt; split_ifs <;> omega
  have hStepF u p isC wi wj u' p' (hM : m = ⟨isC, wi, wj, ⟨u', p'⟩⟩) (huE : decide (cutPos < e) = u) (hpE : e1ProxAt B0 cutPos e = p) :
      (psiMoves301 3 u p).find? (fun x => x.1 == isC && x.2.1 == wi && x.2.2.1 == wj) = some (isC, wi, wj, u', p') := by
    have hIn := e1MoveAt_mem_edgeMoves6 hB3 hCut he; change m ∈ _ at hIn; unfold e1PhaseAt at hIn; rw [huE, hpE, hM] at hIn
    match u, p with
    | false, 0 => simp [edgeMoves6] at hIn; rcases hIn with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> rfl
    | true, 0 => simp [edgeMoves6] at hIn; rcases hIn with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> rfl
    | false, 1 => simp [edgeMoves6] at hIn; rcases hIn with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
    | true, 1 => simp [edgeMoves6] at hIn
    | false, 2 => simp [edgeMoves6] at hIn; rcases hIn with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
    | true, 2 => simp [edgeMoves6] at hIn; rcases hIn with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
    | _, _ + 3 => simp [edgeMoves6] at hIn
  have hMEq : m = ⟨m.isCut, m.wi, m.wj, ⟨decide (cutPos < e + 1), e1ProxAt B0 cutPos (e + 1)⟩⟩ := by
    cases hm : m with | mk isC wi wj nxt => rw [hm] at hNext; exact congrArg (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PsiMove.mk isC wi wj) hNext
  rcases h2 with hp | hp | hp <;> simpa [hp] using hStepF _ _ m.isCut m.wi m.wj _ _ hMEq rfl hp

theorem buildE1OffMoves_len (cutPos : Nat) : ∀ n e0, (buildE1OffMoves cutPos e0 n).length = n | 0, _ => rfl | m + 1, e0 => by unfold buildE1OffMoves; simp [buildE1OffMoves_len cutPos m (e0 + 1)]
theorem buildE1CutEpMoves_len (B0 cutPos : Nat) : ∀ n e0, (buildE1CutEpMoves B0 cutPos e0 n).length = n | 0, _ => rfl | m + 1, e0 => by unfold buildE1CutEpMoves; simp [buildE1CutEpMoves_len B0 cutPos m (e0 + 1)]

theorem buildE1Moves_getD (psiMode B0 cutPos : Nat) (hPsi : psiMode = 0 ∨ psiMode = 3) :
    ∀ len e0 q, q < len → (if psiMode == 0 then buildE1OffMoves cutPos e0 len else buildE1CutEpMoves B0 cutPos e0 len).getD q default = if psiMode == 0 then (decide (e0 + q = cutPos), 0, 0) else let m := e1MoveAt B0 cutPos (e0 + q); (m.isCut, m.wi, m.wj) := by
  intro len; induction len with | zero => intro _ _ h; omega | succ k ih =>
    intro e0 q hq; rcases hPsi with rfl | rfl <;> cases q with
    | zero => simp [buildE1OffMoves, buildE1CutEpMoves, List.getD]
    | succ r => simpa [buildE1OffMoves, buildE1CutEpMoves, List.getD, show e0 + 1 + r = e0 + (r + 1) by omega] using ih (e0 + 1) r (by omega)

theorem vertexCutFlags301_eq_of_moves (psiMode : Nat) (hPsi : psiMode = 0 ∨ psiMode = 3) (B0 cutPos e0 : Nat) (hB3 : 3 ≤ B0) (hCut : cutPos < B0) :
    ∀ len, e0 + len ≤ B0 → ∀ q ≤ len, (vertexCutFlags301 psiMode (decide (cutPos < e0), if psiMode == 0 then 0 else e1ProxAt B0 cutPos e0)
        (if psiMode == 0 then buildE1OffMoves cutPos e0 len else buildE1CutEpMoves B0 cutPos e0 len)).getD q 0 = if psiMode == 3 then cutVOf301 (e1ProxAt B0 cutPos (e0 + q)) else 0 := by
  intro len hle q hq; rcases hPsi with rfl | rfl
  · simp [vertexCutFlags301, List.getD, buildE1OffMoves_len, show q < len + 1 by omega]
  · simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, show ((3 : Nat) == 3) = true from rfl]
    have hGo : ∀ m e, e + m ≤ B0 → vertexCutFlags301 3 (decide (cutPos < e), e1ProxAt B0 cutPos e) (buildE1CutEpMoves B0 cutPos e m) = (List.range (m + 1)).map (fun j => cutVOf301 (e1ProxAt B0 cutPos (e + j))) := fun m => by
      induction m with | zero => intro e _; simp [vertexCutFlags301, buildE1CutEpMoves, vertexCutFlags301.go] | succ k ih =>
        intro e he; unfold vertexCutFlags301 buildE1CutEpMoves; simp only [show ((3 : Nat) != 3) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        have hF := e1Move_find_eq B0 cutPos e hB3 hCut (by omega); have hR := ih (e + 1) (by omega); unfold vertexCutFlags301 at hR
        simp only [show ((3 : Nat) != 3) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hR
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]; simp only [vertexCutFlags301.go, hF, hR, Nat.add_zero]
        congr 1; apply List.map_congr_left; intro j _; dsimp [Function.comp_def]; congr 2; omega
    rw [hGo len e0 hle]; simp [List.getD, show q < len + 1 by omega]

theorem list_sum_take_le (L : List Nat) (k : Nat) : (L.take k).sum ≤ L.sum := by
  induction L generalizing k with | nil => simp | cons _ _ ih => cases k with | zero => simp | succ m => simp only [List.take_succ_cons, List.sum_cons]; have := ih m; omega

theorem pref_add_aft0_eq {K : Nat} (w : List Nat) (hWLen : w.length = K) :
    ∀ t ≤ K, (((List.range K).map fun j => stepBndEdgeCount (w.getD j 0) (w.getD ((j + 1) % K) 0)).take t).sum + aftEdgeCount (w.getD 0 0) = (w.take t).sum + aftEdgeCount (w.getD (t % K) 0) := by
  intro t; induction t with | zero => intro _; simp | succ m ih =>
    intro hm; have hmLt : m < K := by omega
    have hBA x : aftEdgeCount x + befEdgeCount x = x := by
      cases x with | zero => rfl | succ x => cases x with | zero => rfl | succ x => cases x with | zero => rfl | succ n => simp [aftEdgeCount, befEdgeCount]; omega
    have hS1 : (((List.range K).map fun j => stepBndEdgeCount (w.getD j 0) (w.getD ((j + 1) % K) 0)).take (m + 1)).sum = (((List.range K).map fun j => stepBndEdgeCount (w.getD j 0) (w.getD ((j + 1) % K) 0)).take m).sum + stepBndEdgeCount (w.getD m 0) (w.getD ((m + 1) % K) 0) := by
      have ht : m < ((List.range K).map fun j => stepBndEdgeCount (w.getD j 0) (w.getD ((j + 1) % K) 0)).length := by simp [hmLt]
      rw [List.take_succ_eq_append_getElem ht, List.sum_append, List.sum_cons, List.sum_nil, add_zero]; simp
    have hW1 : (w.take (m + 1)).sum = (w.take m).sum + w.getD m 0 := by
      have ht : m < w.length := by omega
      rw [List.take_succ_eq_append_getElem ht, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      simp [List.getD, ht]
    have hIH := ih (by omega); rw [Nat.mod_eq_of_lt hmLt] at hIH; rw [hS1, hW1]; dsimp [stepBndEdgeCount] at hIH ⊢
    have := hBA (w.getD m 0); omega

theorem pref_mod_e1EdgeIdx {K B0 : Nat} (hKPos : 0 < K) (hB0 : 0 < B0) (w : List Nat) (hWLen : w.length = K) (hWSum : w.sum = B0) :
    let pref t := (((List.range K).map fun j => stepBndEdgeCount (w.getD j 0) (w.getD ((j + 1) % K) 0)).take t).sum
    (∀ t < K, (pref t + befEdgeCount (w.getD t 0)) % B0 = e1EdgeIdx B0 w ((t + 1) % K) 0) ∧
    (∀ t < K, w.getD t 0 = 1 → pref t % B0 = e1EdgeIdx B0 w t 0) ∧
    (∀ t < K, 2 ≤ w.getD t 0 → ∀ r, 1 ≤ r → r < w.getD t 0 → (pref t + (r - 1)) % B0 = e1EdgeIdx B0 w t r) := by
  intro pref
  have hAftLe : aftEdgeCount (w.getD 0 0) ≤ B0 := by
    have h0 : w.getD 0 0 ≤ w.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (by rw [List.getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem (by omega))
    unfold aftEdgeCount; split_ifs <;> omega
  have hEq := pref_add_aft0_eq w hWLen
  have hBA x : aftEdgeCount x + befEdgeCount x = x := by
    cases x with | zero => rfl | succ x => cases x with | zero => rfl | succ x => cases x with | zero => rfl | succ n => simp [aftEdgeCount, befEdgeCount]; omega
  have hLe t : (w.take t).sum ≤ B0 := hWSum ▸ list_sum_take_le w t
  refine ⟨fun t ht => ?_, fun t ht h1 => ?_, fun t ht h2 r hr1 _ => ?_⟩
  · have hW1 : (w.take (t + 1)).sum = (w.take t).sum + w.getD t 0 := by
      have hl : t < w.length := by omega
      rw [List.take_succ_eq_append_getElem hl, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      simp [List.getD, hl]
    have hP : pref t + befEdgeCount (w.getD t 0) + aftEdgeCount (w.getD 0 0) = (w.take (t + 1)).sum := by
      have h0 : pref t + aftEdgeCount (w.getD 0 0) = (w.take t).sum + aftEdgeCount (w.getD t 0) := by
        simpa [pref, Nat.mod_eq_of_lt ht] using hEq t (by omega)
      have := hBA (w.getD t 0); rw [hW1]; omega
    rw [show (pref t + befEdgeCount (w.getD t 0)) % B0 = ((w.take (t + 1)).sum + B0 - aftEdgeCount (w.getD 0 0)) % B0 by rw [show (w.take (t + 1)).sum + B0 - aftEdgeCount (w.getD 0 0) = (pref t + befEdgeCount (w.getD t 0)) + B0 by omega, Nat.add_mod_right]]
    dsimp [e1EdgeIdx]; by_cases hL : t + 1 < K
    · rw [Nat.mod_eq_of_lt hL, Nat.add_zero]
    · rw [show t + 1 = K by omega, Nat.mod_self, List.take_of_length_le (by omega), hWSum, List.take_zero, List.sum_nil, Nat.zero_add]
      rw [show B0 + B0 - aftEdgeCount (w.getD 0 0) = (B0 - aftEdgeCount (w.getD 0 0)) + B0 by omega, Nat.add_mod_right]
  · have hP : pref t + aftEdgeCount (w.getD 0 0) = (w.take t).sum := by
      have h0 : pref t + aftEdgeCount (w.getD 0 0) = (w.take t).sum + aftEdgeCount (w.getD t 0) := by
        simpa [pref, Nat.mod_eq_of_lt ht] using hEq t (by omega)
      rw [h1] at h0; simpa [aftEdgeCount] using h0
    dsimp [e1EdgeIdx]
    rw [show (w.take t).sum + B0 - aftEdgeCount (w.getD 0 0) = pref t + B0 by have := hLe t; omega, Nat.add_mod_right]
  · have hP : pref t + aftEdgeCount (w.getD 0 0) = (w.take t).sum + 1 := by
      have h0 : pref t + aftEdgeCount (w.getD 0 0) = (w.take t).sum + aftEdgeCount (w.getD t 0) := by
        simpa [pref, Nat.mod_eq_of_lt ht] using hEq t (by omega)
      have hA1 : aftEdgeCount (w.getD t 0) = 1 := by unfold aftEdgeCount; split_ifs <;> omega
      rw [hA1] at h0; exact h0
    dsimp [e1EdgeIdx]
    have hAft0 : aftEdgeCount (w.getD 0 0) ≤ (w.take t).sum + 1 := by omega
    rw [show (w.take t).sum + r + B0 - aftEdgeCount (w.getD 0 0) = (pref t + (r - 1)) + B0 by omega, Nat.add_mod_right]


/-! ### Section 3: Minimal Pure `d = 3` Central-Complex Alignment Records -/

structure D3CleanCoreAlign (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId : Nat) (hK : shellCount D = sk.K) (skShift : Nat) (hWF : checkSkel301D3WF sk modeId = true) : Type where
  deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D}
  dddFace : Fin sk.dddEdgeNbrs.size → D.Face
  sddFace : (i : Fin sk.K) → Fin (sk.sddEdgeNbrs.getD i.val #[]).size → D.Face
  dssFace : Fin sk.Kp → D.Face
  earFace : Fin sk.ears.size → D.Face
  hDDD_dir : ∀ j : Fin sk.dddEdgeNbrs.size, let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
    let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := (skel301D3Props_of_wf hWF).hd; omega)⟩).val
    dirE (dddFace j) = {(z d0, z d1), (z d1, z d2), (z d2, z d0)}
  hDDD_eq : dddFaces D = Finset.univ.image dddFace
  hSDD_dir : ∀ (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size), let (du, dv, _, _, _) := (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default
    let s := cRing D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) ⟨(i.val + sk.K - earFu0 sk modeId % sk.K) % sk.K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩
    let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := (skel301D3Props_of_wf hWF).hd; omega)⟩).val
    dirE (sddFace i j) = {(s, z du), (z du, z dv), (z dv, s)}
  hSDD_inj : ∀ (i1 i2 : Fin sk.K) j1 j2, sddFace i1 j1 = sddFace i2 j2 → i1 = i2 ∧ j1.val = j2.val
  hDSS_dir : ∀ u : Fin sk.Kp, let sAt idx := cRing D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) ⟨(idx + sk.K - earFu0 sk modeId % sk.K) % sk.K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩
    let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := (skel301D3Props_of_wf hWF).hd; omega)⟩).val
    dirE (dssFace u) = {(sAt (sk.i2f.getD u.val 0), sAt (sk.i2f.getD ((u.val + 1) % sk.Kp) 0)), (sAt (sk.i2f.getD ((u.val + 1) % sk.Kp) 0), z (sk.dssDeep.getD u.val 0)), (z (sk.dssDeep.getD u.val 0), sAt (sk.i2f.getD u.val 0))}
  hDSS_inj : Function.Injective dssFace
  hEar_dir : ∀ e : Fin sk.ears.size, let (rep, fm) := sk.ears[e]
    let sAt idx := cRing D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) ⟨(idx + sk.K - earFu0 sk modeId % sk.K) % sk.K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩
    dirE (earFace e) = {(sAt (sk.i2f.getD rep 0), sAt fm), (sAt fm, sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0)), (sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0), sAt (sk.i2f.getD rep 0))}
  hEar_inj : Function.Injective earFace

structure D3CapGeomAlign (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (hKFull : shellCount D = sk.K + 2) (shift capIdx diag : Nat) (hWF : checkSkel301D3WF sk 3 = true) : Type where
  hCapLt : capIdx < sk.K
  hDiag01 : diag = 0 ∨ diag = 1
  hEarsEmpty : sk.ears = #[]
  deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D}
  dddFace : Fin sk.dddEdgeNbrs.size → D.Face
  sddFace : (i : Fin sk.K) → Fin (sk.sddEdgeNbrs.getD i.val #[]).size → D.Face
  dssFace : Fin sk.K → D.Face
  capFaceA : D.Face
  capFaceB : D.Face
  hDDD_dir : ∀ j : Fin sk.dddEdgeNbrs.size, let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
    let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := (skel301D3Props_of_wf hWF).hd; omega)⟩).val
    dirE (dddFace j) = {(z d0, z d1), (z d1, z d2), (z d2, z d0)}
  hDDD_eq : dddFaces D = Finset.univ.image dddFace
  hSDD_dir : ∀ (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size), let (du, dv, _, _, _) := (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default
    let s := cRing D hT ha0 hKFull shift ⟨if i.val ≤ capIdx then i.val else i.val + 2, by split_ifs <;> omega⟩
    let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := (skel301D3Props_of_wf hWF).hd; omega)⟩).val
    dirE (sddFace i j) = {(s, z du), (z du, z dv), (z dv, s)}
  hSDD_inj : ∀ (i1 i2 : Fin sk.K) j1 j2, sddFace i1 j1 = sddFace i2 j2 → i1 = i2 ∧ j1.val = j2.val
  hDSS_dir : ∀ u : Fin sk.K, let idx t := if t ≤ capIdx then t else t + 2; let rAt j hj := cRing D hT ha0 hKFull shift ⟨j, hj⟩
    let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := (skel301D3Props_of_wf hWF).hd; omega)⟩).val
    let hU : idx u.val < sk.K + 2 := by dsimp [idx]; split_ifs <;> omega
    let hN : idx ((u.val + 1) % sk.K) < sk.K + 2 := by dsimp [idx]; have := Nat.mod_lt (u.val + 1) (Nat.zero_lt_of_lt hCapLt); split_ifs <;> omega
    dirE (dssFace u) = {(rAt (idx u.val) hU, rAt (idx ((u.val + 1) % sk.K)) hN), (rAt (idx ((u.val + 1) % sk.K)) hN, z (sk.dssDeep.getD u.val 0)), (z (sk.dssDeep.getD u.val 0), rAt (idx u.val) hU)}
  hDSS_inj : Function.Injective dssFace
  hCap_dir : let rAt j hj := cRing D hT ha0 hKFull shift ⟨j, hj⟩
    let sI := rAt capIdx (by omega); let sA := rAt (capIdx + 1) (by omega); let sB := rAt (capIdx + 2) (by omega)
    let sN := rAt (if (capIdx + 1) % sk.K ≤ capIdx then (capIdx + 1) % sk.K else (capIdx + 1) % sk.K + 2) (by have := Nat.mod_lt (capIdx + 1) (Nat.zero_lt_of_lt hCapLt); split_ifs <;> omega)
    if diag = 0 then dirE capFaceA = {(sI, sB), (sB, sN), (sN, sI)} ∧ dirE capFaceB = {(sI, sA), (sA, sB), (sB, sI)}
    else dirE capFaceA = {(sI, sA), (sA, sN), (sN, sI)} ∧ dirE capFaceB = {(sA, sB), (sB, sN), (sN, sA)}
  hCap_ne : capFaceA ≠ capFaceB

structure D3ExcisedGeomAlign (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId : Nat) (hK : shellCount D = sk.K) (skShift : Nat) (hWF : checkSkel301D3WF sk modeId = true)
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar) (word : List Nat) (tCut rCut cutPos : Nat) : Type
    extends D3CleanCoreAlign D hT ha0 sk modeId hK skShift hWF where
  hOOO : oooBoundaryEdges D = {boundaryPrev D kEar, kEar}
  hTcutLt : tCut < sk.K
  hRcutLt : rCut < word.getD tCut 0
  hWLen : word.length = sk.K
  hWSum : word.sum = D.B - 1
  hCutEq : cutPos = e1EdgeIdx (D.B - 1) word tCut rCut
  chordFace : D.Face
  hBndStep : ∀ t : Fin sk.K, let dpSh := dpShift sk.K (earFu0 sk modeId) skShift false
    ownerStep D (if t.val = tCut then word.getD t.val 0 + 1 else word.getD t.val 0) (cBOf D hT ha0 hK dpSh ((t.val + sk.K - 1) % sk.K)) = cBOf D hT ha0 hK dpSh t.val
  hFanDir : ∀ (t : Fin sk.K) (r : Nat), r < word.getD t.val 0 →
    let dpSh := dpShift sk.K (earFu0 sk modeId) skShift false
    let oA := ownerStep D (if t.val = tCut ∧ rCut < r then r + 1 else r) (cBOf D hT ha0 hK dpSh ((t.val + sk.K - 1) % sk.K))
    let oB := if t.val = tCut ∧ r = rCut then ownerStep D 2 (ownerPrev D kEar) else D.boundary.next oA
    let fR := if t.val = tCut ∧ r = rCut then chordFace else boundaryEdgeFace D oA
    (t.val = tCut ∧ r = rCut → oA = ownerPrev D kEar) ∧ (¬(t.val = tCut ∧ r = rCut) → oA ≠ kEar ∧ oA ≠ ownerPrev D kEar) ∧
    dirE fR = {(cRing D hT ha0 hK dpSh t, D.boundary.owner oA), (D.boundary.owner oA, D.boundary.owner oB), (D.boundary.owner oB, cRing D hT ha0 hK dpSh t)}
  hSurvBndUniq : ∀ k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar),
    let dpSh := dpShift sk.K (earFu0 sk modeId) skShift false
    ∃! p : Σ t : Fin sk.K, Fin (word.getD t.val 0), ¬(p.1.val = tCut ∧ p.2.val = rCut) ∧
      ownerStep D (if p.1.val = tCut ∧ rCut < p.2.val then p.2.val + 1 else p.2.val) (cBOf D hT ha0 hK dpSh ((p.1.val + sk.K - 1) % sk.K)) = k
  hSurvPos : ∀ (t : Fin sk.K) (r : Nat), r < word.getD t.val 0 → ¬(t.val = tCut ∧ r = rCut) →
    let dpSh := dpShift sk.K (earFu0 sk modeId) skShift false
    let oA := ownerStep D (if t.val = tCut ∧ rCut < r then r + 1 else r) (cBOf D hT ha0 hK dpSh ((t.val + sk.K - 1) % sk.K))
    (oA.val + D.B - (kEar.val + 1)) % D.B = (e1EdgeIdx (D.B - 1) word t.val r + (D.B - 1) - (cutPos + 1) % (D.B - 1)) % (D.B - 1)


/-! ### Section 4: Compact List, Ring, Euler, Deep-Shell & Link Helpers -/

theorem flatMap_length_eq {α β : Type*} (f : α → List β) :
    ∀ L : List α, (L.flatMap f).length = (L.map (fun x => (f x).length)).sum
  | [] => rfl
  | _ :: xs => by simp [List.flatMap_cons, List.length_append, flatMap_length_eq f xs]

theorem list_range_sum_eq_finset_sum (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih, Fin.sum_univ_castSucc]; rfl

theorem step_sum_lt (f : Nat → Nat) : ∀ n i j, i < n → j < f i →
    ((List.range i).map f).sum + j < ((List.range n).map f).sum
  | 0, _, _, hi, _ => by omega
  | k + 1, i, j, hi, hj => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases he : i = k
    · subst he; omega
    · have := step_sum_lt f k i j (by omega) hj; omega

theorem flatMap_range_getElem {β : Type*} [Inhabited β] (f : Nat → List β) :
    ∀ n i j, i < n → j < (f i).length →
      ((List.range n).flatMap f).getD (((List.range i).map (fun k => (f k).length)).sum + j) default = (f i).getD j default
  | 0, _, _, hi, _ => by omega
  | k + 1, i, j, hi, hj => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases he : i = k
    · subst he
      have hL : ((List.range i).flatMap f).length = ((List.range i).map (fun x => (f x).length)).sum := flatMap_length_eq f _
      rw [List.getD, List.getElem?_append_right (by rw [hL]; omega), hL, Nat.add_sub_cancel_left]; rfl
    · have hLt := step_sum_lt (fun x => (f x).length) k i j (by omega) hj
      have hL : ((List.range k).flatMap f).length = ((List.range k).map (fun x => (f x).length)).sum := flatMap_length_eq f _
      rw [List.getD, List.getElem?_append_left (by rw [hL]; exact hLt)]
      exact flatMap_range_getElem f k i j (by omega) hj

theorem flatMap_getD_of_step {β : Type*} [Inhabited β] (f : Nat → List β) :
    ∀ n idx, idx < ((List.range n).map (fun k => (f k).length)).sum →
      ∃ i j, i < n ∧ j < (f i).length ∧ idx = ((List.range i).map (fun k => (f k).length)).sum + j ∧
        ((List.range n).flatMap f).getD idx default = (f i).getD j default
  | 0, _, h => by simp at h
  | k + 1, idx, h => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at h
    by_cases hlt : idx < ((List.range k).map (fun x => (f x).length)).sum
    · obtain ⟨i, j, hi, hj, hEq, hG⟩ := flatMap_getD_of_step f k idx hlt
      refine ⟨i, j, by omega, hj, hEq, ?_⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.getD, List.getElem?_append_left (by rw [flatMap_length_eq]; exact hlt)]
      exact hG
    · refine ⟨k, idx - ((List.range k).map (fun x => (f x).length)).sum, by omega, by omega, by omega, ?_⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.getD, List.getElem?_append_right (by rw [flatMap_length_eq]; omega), flatMap_length_eq]
      rfl

theorem flatMap_step_inj {f : Nat → Nat} {i1 j1 i2 j2 : Nat}
    (hj1 : j1 < f i1) (hj2 : j2 < f i2)
    (hEq : ((List.range i1).map f).sum + j1 = ((List.range i2).map f).sum + j2) :
    i1 = i2 ∧ j1 = j2 := by
  by_cases h : i1 = i2
  · exact ⟨h, by subst h; omega⟩
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · have := step_sum_lt f i2 i1 j1 hlt hj1; omega
    · have := step_sum_lt f i1 i2 j2 hgt hj2; omega


theorem cRing_shell (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (t : Fin K) :
    cRing D hT ha0 hK sh t ∈ ShellSites D :=
  DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.shellRing_shell (cPatch D hT ha0) _

theorem cRing_inj (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) :
    Function.Injective (cRing D hT ha0 hK sh) := fun a b hab => by
  have hV := congrArg Fin.val ((cPatch D hT ha0).vertex.injective hab)
  dsimp [dihedralShellIdx] at hV
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have h1 := congrArg (fun x => (x + K - sh % K) % K) hV
  exact Fin.ext (by simpa [add_mod_sub_cancel hKPos a.isLt, add_mod_sub_cancel hKPos b.isLt] using h1)

theorem cRing_surj (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) {v : Fin D.m} (hv : v ∈ ShellSites D) :
    ∃ t : Fin K, cRing D hT ha0 hK sh t = v := by
  have hEq : Finset.univ.image (cRing D hT ha0 hK sh) = ShellSites D :=
    Finset.eq_of_subset_of_card_le (fun _ hx => by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact cRing_shell D hT ha0 hK sh t)
      (by rw [Finset.card_image_of_injective _ (cRing_inj D hT ha0 hK sh), Finset.card_fin]; exact hK.le)
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (hEq.symm ▸ hv); exact ⟨t, ht⟩

theorem sso_dir_eq (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (t : Fin K) :
    let hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
    let f := (cPatch D hT ha0).outsideFace ((dihedralShellIdx hKPos sh false t).cast
      ((centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK).symm)
    dirE f =
      {(cRing D hT ha0 hK sh ⟨(t.val + 1) % K, Nat.mod_lt _ hKPos⟩, cRing D hT ha0 hK sh t),
       (cRing D hT ha0 hK sh t, D.boundary.owner (cBOf D hT ha0 hK sh t.val)),
       (D.boundary.owner (cBOf D hT ha0 hK sh t.val), cRing D hT ha0 hK sh ⟨(t.val + 1) % K, Nat.mod_lt _ hKPos⟩)} := by
  intro hKPos f
  have hSz := (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK
  let i := (dihedralShellIdx hKPos sh false t).cast hSz.symm
  have hD := outsideFace_directedEdges (cPatch D hT ha0) ((dihedralShellIdx hKPos sh false t).cast hSz.symm)
  have hRot : finRotate (cPatch D hT ha0).size ((dihedralShellIdx hKPos sh false t).cast hSz.symm) =
      (dihedralShellIdx hKPos sh false ⟨(t.val + 1) % K, Nat.mod_lt _ hKPos⟩).cast hSz.symm := by
    apply Fin.ext; rw [finRotate_val]; dsimp [dihedralShellIdx]
    rw [hSz, Nat.mod_add_mod, Nat.add_assoc]; simp [Nat.add_mod]
  change directedEdges (positiveTriangle f) = _
  rw [hD, hRot, ← DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.owner_supIdx]
  simp only [cRing, cBOf, dihedralShellRing, DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.shellRing, Nat.mod_eq_of_lt t.isLt]
  rfl

theorem clean_outer_step (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅) {K : Nat} (hK : shellCount D = K) (sh : Nat) (t : Fin K) :
    let _hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
    let g := fanDegree D (cRing D hT ha0 hK sh t)
    let a := cBOf D hT ha0 hK sh ((t.val + K - 1) % K)
    let b := cBOf D hT ha0 hK sh t.val
    ownerStep D g a = b ∧
    (∀ r < g, boundaryEdgeApex D (ownerStep D r a) = cRing D hT ha0 hK sh t) ∧
    (∀ r < g, dirE (boundaryEdgeFace D (ownerStep D r a)) =
      {(D.boundary.owner (ownerStep D r a), D.boundary.owner (D.boundary.next (ownerStep D r a))),
       (D.boundary.owner (D.boundary.next (ownerStep D r a)), cRing D hT ha0 hK sh t),
       (cRing D hT ha0 hK sh t, D.boundary.owner (ownerStep D r a))}) := by
  intro hKPos g a b
  have hSz := (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK
  let i := (dihedralShellIdx hKPos sh false t).cast hSz.symm
  have hSym : (finRotate (cPatch D hT ha0).size).symm i =
      (dihedralShellIdx hKPos sh false ⟨(t.val + K - 1) % K, Nat.mod_lt _ hKPos⟩).cast hSz.symm := by
    apply (finRotate (cPatch D hT ha0).size).injective; rw [Equiv.apply_symm_apply]
    apply Fin.ext; rw [finRotate_val]; dsimp [i, dihedralShellIdx]
    rw [hSz, Nat.mod_add_mod, Nat.add_assoc]; simp [Nat.add_mod, prev_next_mod hKPos t.isLt, Nat.mod_eq_of_lt t.isLt]
  have hF := clean_outer_fan_structure D hT (canonicalCoreCover D hT ha0) (cPatch D hT ha0) hClean i
  have hAeq : supIdx (cPatch D hT ha0) ((finRotate (cPatch D hT ha0).size).symm i) = a := by
    rw [hSym]; simp [a, cBOf, Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos)]
  have hBeq : supIdx (cPatch D hT ha0) i = b := by simp [b, i, cBOf, Nat.mod_eq_of_lt t.isLt]
  rw [hAeq, hBeq] at hF
  refine ⟨hF.1, hF.2.1, fun r hr => ?_⟩
  have hD := boundaryEdgeFace_directedEdges D (ownerStep D r a)
  rw [hF.2.1 r hr] at hD; exact hD

theorem fanDeg_lt_B (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅) {K : Nat} (hK : shellCount D = K) (sh : Nat) (t : Fin K)
    (hK2 : 2 ≤ K) : fanDegree D (cRing D hT ha0 hK sh t) < D.B := by
  have hKPos : 0 < K := by omega
  have hF := clean_outer_step D hT ha0 hClean hK sh t
  set g := fanDegree D (cRing D hT ha0 hK sh t)
  set a := cBOf D hT ha0 hK sh ((t.val + K - 1) % K)
  set b := cBOf D hT ha0 hK sh t.val
  by_contra hGe
  let r0 := (b.val + D.B - a.val % D.B) % D.B
  have hr0 : ownerStep D r0 a = b := by
    apply Fin.ext; rw [ownerStep_val]; exact mod_add_sub_eq D.boundary.count_pos b.isLt
  have hr0Lt : r0 < g := lt_of_lt_of_le (Nat.mod_lt _ D.boundary.count_pos) (Nat.le_of_not_lt hGe)
  have hDirP := hF.2.2 r0 hr0Lt; rw [hr0] at hDirP
  have hBP : (cRing D hT ha0 hK sh t, D.boundary.owner b) ∈ dirE (boundaryEdgeFace D b) := by
    rw [hDirP]; simp
  have hSso := sso_dir_eq D hT ha0 hK sh t
  have hSP : (cRing D hT ha0 hK sh t, D.boundary.owner b) ∈ dirE ((cPatch D hT ha0).outsideFace
      ((dihedralShellIdx hKPos sh false t).cast ((centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK).symm)) := by
    rw [hSso]; simp [b]
  have hFE := directed_edge_unique D.normalizedCover _ _ _ hSP hBP
  obtain ⟨_, _, _, hMem0, _, _, _, _⟩ := directed_edge_owners D.normalizedCover _ (show (D.boundary.owner b, cRing D hT ha0 hK sh ⟨(t.val + 1) % K, Nat.mod_lt _ hKPos⟩) ∈ dirE _ by rw [hSso]; simp [b])
  have hMem : cRing D hT ha0 hK sh ⟨(t.val + 1) % K, Nat.mod_lt _ hKPos⟩ ∈ (boundaryEdgeFace D b).val := hFE ▸ hMem0
  obtain ⟨_, _, _, _, _, _, _, _, _, hV⟩ := posTri_of_dir D hDirP
  rw [hV] at hMem; simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
  rcases hMem with h | h | h
  · exact (site_not_others D).2.1 (cRing_shell D hT ha0 hK sh _) |>.2 (h ▸ D.boundary.owner_boundary _)
  · exact (site_not_others D).2.1 (cRing_shell D hT ha0 hK sh _) |>.2 (h ▸ D.boundary.owner_boundary _)
  · have hEqT := congrArg Fin.val (cRing_inj D hT ha0 hK sh h); dsimp at hEqT; have := t.isLt
    by_cases c : t.val + 1 < K <;> [rw [Nat.mod_eq_of_lt c] at hEqT; rw [show t.val + 1 = K by omega, Nat.mod_self] at hEqT] <;> omega

theorem clean_bnd_partition (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅) {K : Nat} (hK : shellCount D = K) (sh : Nat) (hK2 : 2 ≤ K) :
    let f t := fanDegree D (cRing D hT ha0 hK sh t)
    (∑ t : Fin K, f t) = D.B ∧
    (∀ k : Fin D.B, ∃! p : Σ t : Fin K, Fin (f t), ownerStep D p.2.val (cBOf D hT ha0 hK sh ((p.1.val + K - 1) % K)) = k) := by
  intro f
  let hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have hPart := DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.coreStepBnd_partition D hT (canonicalCoreCover D hT ha0) hClean hK hKPos sh false
  have hSt (t : Fin K) :
      DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.coreStepBnd D hT (canonicalCoreCover D hT ha0) hK hKPos sh false t =
        Finset.univ.image (fun r : Fin (f t) => ownerStep D r.val (cBOf D hT ha0 hK sh ((t.val + K - 1) % K))) := by
    have hSz := (centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK
    let i := (dihedralShellIdx hKPos sh false t).cast hSz.symm
    have hF := clean_outer_fan_structure D hT (canonicalCoreCover D hT ha0) (cPatch D hT ha0) hClean i
    have hSym : (finRotate (cPatch D hT ha0).size).symm i =
        (dihedralShellIdx hKPos sh false ⟨(t.val + K - 1) % K, Nat.mod_lt _ hKPos⟩).cast hSz.symm := by
      apply (finRotate (cPatch D hT ha0).size).injective; rw [Equiv.apply_symm_apply]
      apply Fin.ext; rw [finRotate_val]; dsimp [i, dihedralShellIdx]
      rw [hSz, Nat.mod_add_mod, Nat.add_assoc]; simp [Nat.add_mod, prev_next_mod hKPos t.isLt, Nat.mod_eq_of_lt t.isLt]
    have hEq := hF.2.2.1; rw [hSym] at hEq
    refine hEq.trans ?_
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨r, hr⟩ => ⟨r, by simpa [cBOf, Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos)] using hr⟩,
           fun ⟨r, hr⟩ => ⟨r, by simpa [cBOf, Nat.mod_eq_of_lt (Nat.mod_lt _ hKPos)] using hr⟩⟩
  have hStepInj (t : Fin K) {r1 r2 : Nat} (hr1 : r1 < f t) (hr2 : r2 < f t)
      (hEq : ownerStep D r1 (cBOf D hT ha0 hK sh ((t.val + K - 1) % K)) = ownerStep D r2 (cBOf D hT ha0 hK sh ((t.val + K - 1) % K))) : r1 = r2 := by
    have hLt := fanDeg_lt_B D hT ha0 hClean hK sh t hK2
    have hv := congrArg Fin.val hEq; rw [ownerStep_val, ownerStep_val] at hv
    have h1 := congrArg (fun x => (x + D.B - (cBOf D hT ha0 hK sh ((t.val + K - 1) % K)).val % D.B) % D.B) hv
    rw [add_mod_sub_cancel D.boundary.count_pos (lt_trans hr1 hLt),
      add_mod_sub_cancel D.boundary.count_pos (lt_trans hr2 hLt)] at h1; exact h1
  have hCard (t : Fin K) : (DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.coreStepBnd D hT (canonicalCoreCover D hT ha0) hK hKPos sh false t).card = f t := by
    rw [hSt t]
    exact (Finset.card_image_of_injOn fun a _ b _ hab => Fin.ext (hStepInj t a.isLt b.isLt hab)).trans (Finset.card_fin _)
  have hSum : ∑ t : Fin K, f t = D.B := by
    have hU := hPart.1; rw [Finset.empty_union] at hU
    have hC := congrArg Finset.card hU
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion (fun t1 _ t2 _ hne => hPart.2.2 t1 t2 hne)] at hC
    exact (Finset.sum_congr rfl fun t _ => (hCard t).symm).trans hC.symm
  refine ⟨hSum, fun k => ?_⟩
  have hkU : k ∈ Finset.univ.biUnion (DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.coreStepBnd D hT (canonicalCoreCover D hT ha0) hK hKPos sh false) := by
    have := hPart.1; rw [Finset.empty_union] at this; exact this ▸ Finset.mem_univ k
  obtain ⟨pk, _, hkM⟩ := Finset.mem_biUnion.mp hkU
  rw [hSt pk] at hkM; obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hkM
  refine ⟨⟨pk, r⟩, hr, fun q hq => ?_⟩
  have hqM : k ∈ DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.coreStepBnd D hT (canonicalCoreCover D hT ha0) hK hKPos sh false q.1 := by
    rw [hSt q.1]; exact Finset.mem_image.mpr ⟨q.2, Finset.mem_univ _, hq⟩
  have htEq : q.1 = pk := by
    by_contra hne; exact Finset.disjoint_left.mp (hPart.2.2 q.1 pk hne) hqM (by rw [hSt pk]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
  rcases q with ⟨tq, rq⟩; dsimp only at htEq hq; cases htEq
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (hStepInj pk rq.isLt r.isLt (hq.trans hr.symm))))

theorem exists_nz_after {K : Nat} (hK : 0 < K) (w : List Nat) (hw : ∃ j < K, w.getD j 0 ≠ 0) (t : Nat) :
    ∃ d < K, w.getD ((t + d) % K) 0 ≠ 0 ∧ ∀ r < d, w.getD ((t + r) % K) 0 = 0 := by
  obtain ⟨j, hj, hne⟩ := hw
  have hEx : ∃ d, d < K ∧ w.getD ((t + d) % K) 0 ≠ 0 := ⟨(j + K - t % K) % K, Nat.mod_lt _ hK, by rwa [mod_add_sub_eq hK hj]⟩
  exact ⟨Nat.find hEx, (Nat.find_spec hEx).1, (Nat.find_spec hEx).2, fun r hr => by
    by_contra h; exact Nat.find_min hEx hr ⟨lt_trans hr (Nat.find_spec hEx).1, h⟩⟩

theorem d3_euler_clean_faces (D : C30)
    {K d : Nat} (hK : shellCount D = K) (hd : deepCount D = d) (hd3 : d = 3)
    (hDDDLe : (dddFaces D).card ≤ 1) :
    Fintype.card D.Face = (if (dddFaces D).card = 1 then 1 else 0) + (if (dddFaces D).card = 1 then 3 else 4) +
      K + K + D.B := by
  have hF := DiskCovering.N30.Lower.Geometry.GraphTopology.face_count_euler D
  have hM := site_decomposition D
  have hFC : Fintype.card D.Face = D.faces.card := Fintype.card_coe D.faces
  by_cases h1 : (dddFaces D).card = 1
  · simp only [h1, ↓reduceIte]; omega
  · have h0 : (dddFaces D).card = 0 := by omega
    simp only [h0, show (0 : Nat) ≠ 1 by omega, ↓reduceIte]; omega


theorem dssAtFull_spec {sk : Skel301} {m : Nat} (P3 : Skel301D3Props sk m) :
    (∀ u < sk.Kp, (mkSkelMeta301 sk m).dssAtFull.getD (sk.i2f.getD u 0) none = some u) ∧
    (∀ i < sk.K, (sk.ears.toList.map (·.2)).contains i = true → (mkSkelMeta301 sk m).dssAtFull.getD i none = none) := by
  have hFold : ∀ L : List Nat, (∀ x ∈ L, x < sk.Kp) → L.Nodup →
      ∀ (acc : Array (Option Nat)), acc.size = sk.K →
      (∀ u ∈ L, (L.foldl (fun a k => a.set! (sk.i2f.getD k 0) (some k)) acc).getD (sk.i2f.getD u 0) none = some u) ∧
      (∀ p, p < sk.K → (∀ u ∈ L, sk.i2f.getD u 0 ≠ p) → (L.foldl (fun a k => a.set! (sk.i2f.getD k 0) (some k)) acc).getD p none = acc.getD p none) := by
    intro L; induction L with
    | nil => intro _ _ acc _; exact ⟨fun _ h => (nomatch h), fun _ _ _ => rfl⟩
    | cons k ks ih =>
      intro hB hND acc hSz; rcases List.nodup_cons.mp hND with ⟨hkNot, hksND⟩
      have hStepSz : (acc.set! (sk.i2f.getD k 0) (some k)).size = sk.K := by simp [hSz]
      have hIH := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx)) hksND _ hStepSz
      have hSetG p (hp : p < sk.K) : (acc.set! (sk.i2f.getD k 0) (some k)).getD p none = if p = sk.i2f.getD k 0 then some k else acc.getD p none := by
        set idx := sk.i2f.getD k 0
        rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (show p < (acc.setIfInBounds idx (some k)).size by rw [Array.size_setIfInBounds, hSz]; exact hp), Option.getD_some,
          Array.getElem?_eq_getElem (by rw [hSz]; exact hp), Option.getD_some,
          Array.getElem_setIfInBounds (by rw [hSz]; exact hp)]
        by_cases he : p = idx
        · rw [ite_eq_left he, ite_eq_left he.symm]
        · rw [ite_eq_right he, ite_eq_right (Ne.symm he)]
      refine ⟨fun u hu => ?_, fun p hp hno => ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hmem
        · rw [List.foldl_cons, hIH.2 _ (P3.hI2fLt u (hB u (List.mem_cons_self ..))) (fun v hv he => hkNot (by rwa [← P3.i2fInj (hB v (List.mem_cons_of_mem _ hv)) (hB u (List.mem_cons_self ..)) he])), hSetG _ (P3.hI2fLt u (hB u (List.mem_cons_self ..))), ite_eq_left rfl]
        · rw [List.foldl_cons]; exact hIH.1 u hmem
      · rw [List.foldl_cons, hIH.2 p hp (fun v hv => hno v (List.mem_cons_of_mem _ hv)), hSetG p hp, ite_eq_right (Ne.symm (hno k (List.mem_cons_self ..)))]
  have hMain := hFold (List.range sk.Kp) (fun _ hx => List.mem_range.mp hx) List.nodup_range (Array.replicate sk.K none) (by simp)
  have hDef : (mkSkelMeta301 sk m).dssAtFull = (List.range sk.Kp).foldl (fun a k => a.set! (sk.i2f.getD k 0) (some k)) (Array.replicate sk.K none) := rfl
  refine ⟨fun u hu => by rw [hDef]; exact hMain.1 u (List.mem_range.mpr hu), fun i hi hmem => ?_⟩
  rw [hDef, hMain.2 i hi (fun u hu he => by
    obtain ⟨p, hp, hfm⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
    exact P3.hEarNotI2f u (List.mem_range.mp hu) p hp (he.trans hfm.symm))]
  simp [Array.getD]

theorem ear_find_eq {sk : Skel301} {m : Nat} (P3 : Skel301D3Props sk m) {p : Nat} :
    (∀ e : Fin sk.ears.size, sk.ears[e].2 = p →
      (mkSkelMeta301 sk m).ears.toList.find? (fun x => x.2.2.1 == p) =
        some (sk.ears[e].1, sk.i2f.getD sk.ears[e].1 0, sk.ears[e].2, sk.i2f.getD ((sk.ears[e].1 + 1) % sk.Kp) 0)) ∧
    ((sk.ears.toList.map (·.2)).contains p = false →
      (mkSkelMeta301 sk m).ears.toList.find? (fun x => x.2.2.1 == p) = none) := by
  have hL : (mkSkelMeta301 sk m).ears.toList = sk.ears.toList.map (fun (rep, fm) => (rep, sk.i2f.getD rep 0, fm, sk.i2f.getD ((rep + 1) % sk.Kp) 0)) := by
    simp [mkSkelMeta301]
  rw [hL]; refine ⟨fun e he => ?_, fun hno => ?_⟩
  · have hGo : ∀ L : List (Nat × Nat), (L.map (·.2)).Nodup → ∀ rep fm, (rep, fm) ∈ L → fm = p →
        (L.map (fun (r, f) => (r, sk.i2f.getD r 0, f, sk.i2f.getD ((r + 1) % sk.Kp) 0))).find? (fun x => x.2.2.1 == p) =
          some (rep, sk.i2f.getD rep 0, fm, sk.i2f.getD ((rep + 1) % sk.Kp) 0) := by
      intro L; induction L with
      | nil => intro _ _ _ h; nomatch h
      | cons a as ih =>
        intro hnd rep fm hm hfm; rcases List.nodup_cons.mp hnd with ⟨hNot, hnd'⟩
        rcases List.mem_cons.mp hm with rfl | hmem
        · simp [hfm]
        · have hne : a.2 ≠ p := fun h => hNot (by change a.2 ∈ _; rw [h, ← hfm]; exact List.mem_map_of_mem (f := Prod.snd) hmem)
          simp only [List.map_cons, List.find?_cons, beq_false_of_ne hne]
          exact ih hnd' rep fm hmem hfm
    exact hGo sk.ears.toList P3.hEarFmND sk.ears[e].1 sk.ears[e].2 (Array.getElem_mem_toList e.isLt) he
  · rw [List.find?_eq_none]
    intro x hx hbeq; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact absurd (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q, hq, beq_iff_eq.mp hbeq⟩)) (by rw [hno]; decide)

theorem ear_mem_iff {sk : Skel301} {m : Nat} (p : Nat) :
    ((mkSkelMeta301 sk m).earFu.contains p = true ↔ p ∈ sk.ears.toList.map (fun x => sk.i2f.getD x.1 0)) ∧
    ((mkSkelMeta301 sk m).earFm.contains p = true ↔ p ∈ sk.ears.toList.map (·.2)) ∧
    ((mkSkelMeta301 sk m).earFv.contains p = true ↔ p ∈ sk.ears.toList.map (fun x => sk.i2f.getD ((x.1 + 1) % sk.Kp) 0)) := by
  simp [mkSkelMeta301, List.mem_map]

theorem ear_fm_inj {sk : Skel301} {m : Nat} (P3 : Skel301D3Props sk m) {e1 e2 : Fin sk.ears.size}
    (h : sk.ears[e1].2 = sk.ears[e2].2) : e1 = e2 := by
  have hND := List.nodup_iff_injective_getElem.mp P3.hEarFmND
  have hEq := hND (a₁ := ⟨e1.val, by simp⟩) (a₂ := ⟨e2.val, by simp⟩) (by simpa using h)
  exact Fin.ext (Fin.mk.inj hEq)

theorem ssoInnerFt_spec {sk : Skel301} {m : Nat} {i : Nat} (hi : i < sk.K) :
    (mkSkelMeta301 sk m).ssoInnerFt.getD i 2 =
      if (mkSkelMeta301 sk m).earFu.contains i || (mkSkelMeta301 sk m).earFm.contains i then 6 else 2 := by
  unfold mkSkelMeta301; simp [Array.getD, hi]


theorem nodup_flatMap_range {β : Type*} (f : Nat → List β) (n : Nat)
    (h1 : ∀ t < n, (f t).Nodup)
    (h2 : ∀ t1 t2, t1 < n → t2 < n → t1 ≠ t2 → ∀ x ∈ f t1, x ∉ f t2) :
    ((List.range n).flatMap f).Nodup := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
    refine ⟨ih (fun t ht => h1 t (Nat.lt_succ_of_lt ht)) (fun a b ha hb => h2 a b (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb)), h1 k (Nat.lt_succ_self k), fun x hx y hy hEq => ?_⟩
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    exact h2 t k (Nat.lt_succ_of_lt (List.mem_range.mp ht)) (Nat.lt_succ_self k) (Nat.ne_of_lt (List.mem_range.mp ht)) x hxt (hEq ▸ hy)

theorem nodup_append_ty {α : Type*} (ty : α → Nat) {L1 L2 : List α}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (hd : ∀ x ∈ L1, ∀ y ∈ L2, ty x ≠ ty y) : (L1 ++ L2).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun x hx y hy h => hd x hx y hy (congrArg ty h)⟩

theorem dss_ear_sum_eq {sk : Skel301} {m : Nat} (P3 : Skel301D3Props sk m) (fu0 : Nat) :
    let meta_ := mkSkelMeta301 sk m
    ((List.range sk.K).map fun t =>
      let p := (fu0 + t) % sk.K
      (if meta_.earFu.contains p || meta_.earFm.contains p then 0 else 1) +
      (if meta_.earFm.contains p then 2 else 0)).sum = sk.K := by
  intro meta_
  have hKPos : 0 < sk.K := by have := P3.hK; omega
  rw [list_range_sum_eq_finset_sum]
  let g (i : Fin sk.K) := (if meta_.earFu.contains i.val || meta_.earFm.contains i.val then 0 else 1) + (if meta_.earFm.contains i.val then 2 else 0)
  have hRot : (∑ t : Fin sk.K, g ⟨(fu0 + t.val) % sk.K, Nat.mod_lt _ hKPos⟩) = ∑ i : Fin sk.K, g i :=
    Fintype.sum_equiv (Equiv.ofBijective (fun t : Fin sk.K => ⟨(fu0 + t.val) % sk.K, Nat.mod_lt _ hKPos⟩)
      ⟨fun a b h => Fin.ext (by have := congrArg (fun x => (x + sk.K - fu0 % sk.K) % sk.K) (congrArg Fin.val h); simpa [add_mod_sub_cancel hKPos a.isLt, add_mod_sub_cancel hKPos b.isLt] using this),
       fun q => ⟨⟨(q.val + sk.K - fu0 % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩, Fin.ext (mod_add_sub_eq hKPos q.isLt)⟩⟩) _ _ fun _ => rfl
  change (∑ t : Fin sk.K, g ⟨(fu0 + t.val) % sk.K, Nat.mod_lt _ hKPos⟩) = sk.K; rw [hRot]
  let FU : Finset (Fin sk.K) := Finset.univ.image fun e : Fin sk.ears.size => ⟨sk.i2f.getD sk.ears[e].1 0, P3.hI2fLt _ (P3.hEars _ (Array.getElem_mem_toList e.isLt)).1⟩
  let FM : Finset (Fin sk.K) := Finset.univ.image fun e : Fin sk.ears.size => ⟨sk.ears[e].2, by have h := (P3.hEars sk.ears[e] (Array.getElem_mem_toList e.isLt)).2.1; rw [h]; exact Nat.mod_lt _ hKPos⟩
  have hInU (i : Fin sk.K) : meta_.earFu.contains i.val = true ↔ i ∈ FU := by
    rw [(ear_mem_iff i.val).1]; simp only [FU, Finset.mem_image, Finset.mem_univ, true_and, List.mem_map]
    refine ⟨fun ⟨p, hp, hE⟩ => ?_, fun ⟨e, hE⟩ => ⟨sk.ears[e], Array.getElem_mem_toList e.isLt, congrArg Fin.val hE⟩⟩
    obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hp; have hk' : k < sk.ears.size := by simpa using hk
    exact ⟨⟨k, hk'⟩, Fin.ext (by change sk.i2f.getD (sk.ears[k]'hk').1 0 = i.val; rw [show sk.ears[k]'hk' = p by simpa using hEq]; exact hE)⟩
  have hInM (i : Fin sk.K) : meta_.earFm.contains i.val = true ↔ i ∈ FM := by
    rw [(ear_mem_iff i.val).2.1]; simp only [FM, Finset.mem_image, Finset.mem_univ, true_and, List.mem_map]
    refine ⟨fun ⟨p, hp, hE⟩ => ?_, fun ⟨e, hE⟩ => ⟨sk.ears[e], Array.getElem_mem_toList e.isLt, congrArg Fin.val hE⟩⟩
    obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hp; have hk' : k < sk.ears.size := by simpa using hk
    exact ⟨⟨k, hk'⟩, Fin.ext (by change (sk.ears[k]'hk').2 = i.val; rw [show sk.ears[k]'hk' = p by simpa using hEq]; exact hE)⟩
  have hDisj : Disjoint FU FM := Finset.disjoint_left.mpr fun i h1 h2 => by
    obtain ⟨e1, _, he1⟩ := Finset.mem_image.mp h1; obtain ⟨e2, _, he2⟩ := Finset.mem_image.mp h2
    exact P3.hEarNotI2f sk.ears[e1].1 (P3.hEars _ (Array.getElem_mem_toList e1.isLt)).1 sk.ears[e2] (Array.getElem_mem_toList e2.isLt) (congrArg Fin.val (he1.trans he2.symm))
  have hCFM : FM.card = sk.ears.size := by
    rw [Finset.card_image_of_injective _ (fun a b h => ear_fm_inj P3 (congrArg Fin.val h)), Finset.card_fin]
  have hCFU : FU.card = sk.ears.size := by
    rw [Finset.card_image_of_injective _ (fun a b h => ear_fm_inj P3 (by
      have ha := (P3.hEars sk.ears[a] (Array.getElem_mem_toList a.isLt)).2.1
      have hb := (P3.hEars sk.ears[b] (Array.getElem_mem_toList b.isLt)).2.1
      have hv : sk.i2f.getD sk.ears[a].1 0 = sk.i2f.getD sk.ears[b].1 0 := congrArg Fin.val h
      rw [ha, hb, hv])), Finset.card_fin]
  have hSum : ∑ i : Fin sk.K, g i = (Finset.univ \ (FU ∪ FM)).card + 2 * FM.card := by
    have h1 : (Finset.univ \ (FU ∪ FM)).card = ∑ i : Fin sk.K, if i ∈ FU ∪ FM then 0 else 1 := by
      rw [Finset.card_eq_sum_ones, Finset.sdiff_eq_filter]; simp [Finset.sum_ite]
    rw [h1, Finset.card_eq_sum_ones, show 2 * (∑ _ ∈ FM, 1) = ∑ i : Fin sk.K, if i ∈ FM then 2 else 0 by simp; ring,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [g]; simp [Finset.mem_union, ← hInU, ← hInM]
  have hSub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (FU ∪ FM))
  rw [Finset.card_union_of_disjoint hDisj, hCFU, hCFM, Finset.card_univ, Fintype.card_fin] at hSub
  rw [hSum, hCFM]; omega

theorem linkORB_eq_oLB_gen (meta_ : SkelMeta301) (iP : Nat)
    {sp sc : K301LocalState} (hStep : k301ValidStep sp sc = true) (hsc1 : sc.1 = 1)
    (cC cN : Bool) (oL oR : Int) (hP : Bool) (hO : cN = true → oR = oL) :
    linkORB301 meta_ iP sp sc cC cN oR hP =
      if sc.2 ≤ 1 then meta_.o4 (if hP then iP else 0) (Int.ofNat sc.2) 0 cN oL
      else meta_.oWide (Int.ofNat (sc.2 - 2)) 0 := by
  have hO4Eq {i : Nat} {u v p1 p2 : Int} : meta_.o4 i u v false p1 = meta_.o4 i u v false p2 := by simp only [SkelMeta301.o4, Bool.false_eq_true, ↓reduceIte]
  rcases sp with ⟨gp, tp⟩; rcases sc with ⟨gc, tc⟩; dsimp only at hsc1; subst hsc1
  cases gp with
  | zero =>
    unfold k301ValidStep at hStep; simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hStep
    unfold linkORB301; simp only [beq_self_eq_true, ↓reduceIte, Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.and_one_is_mod]
    have hMod : (tp / 2) % 2 = tc - 2 ∧ tp % 2 = 0 ∧ ¬(tc ≤ 1) := by rcases hStep with ⟨_, h⟩ | ⟨h1, h2⟩ <;> omega
    simp [hMod.1, hMod.2.1, hMod.2.2]
  | succ gp1 =>
    unfold linkORB301; simp only [show ((gp1 + 1) == 0) = false from rfl, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, show ¬(1 ≥ 2) by omega, show (1 == 1) = true from rfl, Bool.and_true]
    have hTc : (gp1 = 0 ∧ tc = 0) ∨ (1 ≤ gp1 ∧ tc = 1) := by
      cases gp1 with
      | zero => simp [k301ValidStep] at hStep; exact Or.inl ⟨rfl, by rcases hStep with ⟨_, rfl⟩ | ⟨rfl, _⟩; rfl⟩
      | succ k => simp [k301ValidStep] at hStep; exact Or.inr ⟨Nat.succ_pos k, by rcases hStep with ⟨_, rfl⟩ | ⟨rfl, _⟩; rfl⟩
    rw [show ((cC || cN) && !(cC && !cN)) = cN by cases cC <;> cases cN <;> rfl,
      show (if gp1 + 1 ≥ 2 then (1 : Int) else 0) = Int.ofNat tc by rcases hTc with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ <;> [rfl; (rw [ite_eq_left (by omega : gp1 + 1 ≥ 2)]; rfl)]]
    have hLe : tc ≤ 1 := by rcases hTc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    rw [ite_eq_left hLe]
    cases cN with | false => exact hO4Eq | true => rw [hO rfl]

theorem central_sdd_dss_iso (D : C30) (sk : Skel301) (modeId : Nat) (P3 : Skel301D3Props sk modeId)
    (vRole : Fin D.m → V301) (wiB wjB : Fin D.B → Int) (cutOpt : Option (Fin D.B × Int × Int))
    (deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D})
    (sAt : Fin sk.K → Fin D.m) (hsS : ∀ i, sAt i ∈ ShellSites D) (hsInj : Function.Injective sAt)
    (vsi : Fin sk.K → V301) (hSR : ∀ i, vRole (sAt i) = vsi i)
    (hDR : ∀ dj : Fin sk.d, vRole (deepBij dj).val = (mkSkelMeta301 sk modeId).dv.getD dj.val default)
    (dddF : Fin sk.dddEdgeNbrs.size → D.Face) (hDDD_eq : dddFaces D = Finset.univ.image dddF)
    (hDDD_dir : ∀ j : Fin sk.dddEdgeNbrs.size, let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
      let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
      dirE (dddF j) = {(z d0, z d1), (z d1, z d2), (z d2, z d0)})
    (sddF : (i : Fin sk.K) → Fin (sk.sddEdgeNbrs.getD i.val #[]).size → D.Face)
    (hSDD_dir : ∀ (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size) du dv fd fsv fsu,
      (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default = (du, dv, fd, fsv, fsu) →
      let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
      dirE (sddF i j) = {(sAt i, z du), (z du, z dv), (z dv, sAt i)})
    (hSDD_inj : ∀ (i1 i2 : Fin sk.K) j1 j2, sddF i1 j1 = sddF i2 j2 → i1 = i2 ∧ j1.val = j2.val)
    (dssF : Fin sk.Kp → D.Face)
    (hDSS_dir : ∀ u : Fin sk.Kp, let hKPos : 0 < sk.K := by have := P3.hK; omega
      let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
      dirE (dssF u) = {(sAt ⟨sk.i2f.getD u.val 0 % sk.K, Nat.mod_lt _ hKPos⟩, sAt ⟨sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩),
        (sAt ⟨sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩, z (sk.dssDeep.getD u.val 0)),
        (z (sk.dssDeep.getD u.val 0), sAt ⟨sk.i2f.getD u.val 0 % sk.K, Nat.mod_lt _ hKPos⟩)})
    (ftDss : Fin sk.Kp → Nat)
    (hDssOpp : ∀ u : Fin sk.Kp, let hKPos : 0 < sk.K := by have := P3.hK; omega
      ∃ fO : D.Face, (sAt ⟨sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩, sAt ⟨sk.i2f.getD u.val 0 % sk.K, Nat.mod_lt _ hKPos⟩) ∈ dirE fO ∧ canonFaceType301 D fO = ftDss u) :
    let hKPos : 0 < sk.K := by have := P3.hK; omega
    let zAt (u : Fin sk.Kp) := (deepBij ⟨sk.dssDeep.getD u.val 0 % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
    let odInt := mkOdInt301 D sk modeId hKPos sAt zAt
    (∀ e, odInt e.swap = -odInt e) ∧
    (∀ a b, a ∈ ShellSites D ∨ a ∈ BoundarySites D → b ∈ ShellSites D ∨ b ∈ BoundarySites D → odInt (a, b) = 0) ∧
    (∀ j, FaceIso301 D vRole odInt wiB wjB cutOpt (dddF j) ((dddSymDescs (mkSkelMeta301 sk modeId) sk).getD j.val default)) ∧
    (∀ i j, FaceIso301 D vRole odInt wiB wjB cutOpt (sddF i j) ((sddSymDescs (mkSkelMeta301 sk modeId) sk i.val (vsi i)).getD j.val default)) ∧
    (∀ u : Fin sk.Kp, FaceIso301 D vRole odInt wiB wjB cutOpt (dssF u)
      (dssSymDesc (mkSkelMeta301 sk modeId) sk u.val (vsi ⟨sk.i2f.getD u.val 0 % sk.K, Nat.mod_lt _ hKPos⟩)
        (vsi ⟨sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩) (ftDss u))) := by
  intro hKPos zAt odInt
  have hKpPos : 0 < sk.Kp := by have := P3.hKp; omega
  have hd3 : sk.d = 3 := P3.hd
  let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by omega)⟩).val
  have hDz k : z k ∈ DeepSites D := (deepBij _).property
  have hZR k (hk : k < 3) : vRole (z k) = (mkSkelMeta301 sk modeId).dv.getD k default := by
    have hlt : k < sk.d := by omega
    have h := hDR ⟨k, hlt⟩; dsimp only [z]
    rwa [show (⟨k % sk.d, Nat.mod_lt _ (by omega)⟩ : Fin sk.d) = ⟨k, hlt⟩ from Fin.ext (Nat.mod_eq_of_lt hlt)]
  have hDisj i u : sAt i ≠ zAt u := fun h => (site_not_others D).2.1 (hsS i) |>.1 (h ▸ hDz _)
  have hNoZ a (ha : a ∈ ShellSites D ∨ a ∈ BoundarySites D) u : a ≠ zAt u := fun h => ha.elim (fun s => (site_not_others D).2.1 s |>.1 (h ▸ hDz _)) (fun b => (site_not_others D).2.2 b |>.1 (h ▸ hDz _))
  have hOdAnti := mkOdInt301_antisymm D sk modeId hKPos sAt zAt hDisj
  have hOdNoZ a b ha hb := mkOdInt301_zero_of_no_z D sk modeId hKPos sAt zAt (hNoZ a ha) (hNoZ b hb)
  have hOdDD (a b : Fin D.m) (ha : a ∈ DeepSites D) (hb : b ∈ DeepSites D) := mkOdInt301_zero_of_two_z D sk modeId hKPos sAt zAt hsS ha hb
  have hOdSdd (i : Fin sk.K) (hNE : (sk.sddEdgeNbrs.getD i.val #[]).isEmpty = false) (a b : Fin D.m) (hT : a = sAt i ∨ b = sAt i) := mkOdInt301_zero_of_sdd D sk modeId P3 sAt hsInj zAt hDisj (i := i) hNE hT
  have hZAdj (u : Fin sk.Kp) (hL : sk.dssLeftIsSdd.getD u.val false = false) : zAt u = zAt ⟨(u.val + sk.Kp - 1) % sk.Kp, Nat.mod_lt _ hKpPos⟩ := by
    have h0 := P3.hDssL u.val u.isLt; rw [hL] at h0
    have hEmp : (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]).isEmpty = true := by
      cases hb : (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]).isEmpty
      · rw [hb] at h0; cases h0
      · rfl
    dsimp only [zAt]; congr 2; exact Fin.ext (by dsimp; rw [P3.hSddEmpty u.val u.isLt hEmp])
  have hDssVals := mkOdInt301_dss_vals D sk modeId P3 sAt hsInj zAt hDisj hZAdj
  have hDssIso (u : Fin sk.Kp) : FaceIso301 D vRole odInt wiB wjB cutOpt (dssF u)
      (dssSymDesc (mkSkelMeta301 sk modeId) sk u.val (vsi ⟨sk.i2f.getD u.val 0 % sk.K, Nat.mod_lt _ hKPos⟩)
        (vsi ⟨sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩) (ftDss u)) := by
    let uP : Fin sk.Kp := ⟨(u.val + sk.Kp - 1) % sk.Kp, Nat.mod_lt _ hKpPos⟩
    let uN : Fin sk.Kp := ⟨(u.val + 1) % sk.Kp, Nat.mod_lt _ hKpPos⟩
    let iU : Fin sk.K := ⟨sk.i2f.getD u.val 0 % sk.K, Nat.mod_lt _ hKPos⟩
    let iN : Fin sk.K := ⟨sk.i2f.getD uN.val 0 % sk.K, Nat.mod_lt _ hKPos⟩
    have hiU : iU.val = sk.i2f.getD u.val 0 := Nat.mod_eq_of_lt (P3.hI2fLt u.val u.isLt)
    have hiN : iN.val = sk.i2f.getD uN.val 0 := Nat.mod_eq_of_lt (P3.hI2fLt uN.val uN.isLt)
    have hPN : (uN.val + sk.Kp - 1) % sk.Kp = u.val := by have := pred_mod_eq hKpPos (a := u.val); rwa [Nat.mod_eq_of_lt u.isLt] at this
    have hR : ∃ fR : D.Face, (zAt u, sAt iN) ∈ dirE fR ∧ canonFaceType301 D fR = if sk.dssRightIsSdd.getD u.val false then 3 else 2 := by
      cases hRS : sk.dssRightIsSdd.getD u.val false with
      | true =>
        have h0 := P3.hDssR u.val u.isLt; rw [hRS] at h0
        have hNE : (sk.sddEdgeNbrs.getD iN.val #[]).isEmpty = false := by
          rw [hiN]; cases hb : (sk.sddEdgeNbrs.getD (sk.i2f.getD uN.val 0) #[]).isEmpty
          · rfl
          · rw [hb] at h0; cases h0
        have hSz := (arr_ne_emp _).mp hNE
        rcases hx : (sk.sddEdgeNbrs.getD iN.val #[]).getD 0 default with ⟨du, dv, fd, fsv, fsu⟩
        have hEnd := (P3.hSddEnds uN.val uN.isLt (by rwa [← hiN])).1; rw [← hiN, hx] at hEnd; dsimp only at hEnd; rw [hPN] at hEnd
        have hSD := hSDD_dir iN ⟨0, hSz⟩ du dv fd fsv fsu hx; obtain ⟨a, b, c, _, _, _, _, _, _, hfv⟩ := posTri_of_dir D hSD
        exact ⟨sddF iN ⟨0, hSz⟩, by rw [hSD]; simp [zAt, hEnd], (canonFaceType301_eq_of_types D _ a b c hfv).2.1 (hsS _) (hDz _) (hDz _)⟩
      | false =>
        have h0 := P3.hDssR u.val u.isLt; rw [hRS] at h0
        have hEmp : (sk.sddEdgeNbrs.getD (sk.i2f.getD uN.val 0) #[]).isEmpty = true := by
          cases hb : (sk.sddEdgeNbrs.getD (sk.i2f.getD uN.val 0) #[]).isEmpty
          · rw [hb] at h0; cases h0
          · rfl
        have hE := P3.hSddEmpty uN.val uN.isLt hEmp; rw [hPN] at hE
        have hDN := hDSS_dir uN; dsimp only at hDN; obtain ⟨a, b, c, _, _, _, _, _, _, hfv⟩ := posTri_of_dir D hDN
        exact ⟨dssF uN, by rw [hDN]; dsimp only [zAt, iN, uN]; rw [hE]; simp [uN], (canonFaceType301_eq_of_types D _ a b c hfv).2.2.1 (hsS _) (hsS _) (hDz _)⟩
    have hL : ∃ fL : D.Face, (sAt iU, zAt u) ∈ dirE fL ∧ canonFaceType301 D fL = if sk.dssLeftIsSdd.getD u.val false then 3 else 2 := by
      cases hLS : sk.dssLeftIsSdd.getD u.val false with
      | true =>
        have h0 := P3.hDssL u.val u.isLt; rw [hLS] at h0
        have hNE : (sk.sddEdgeNbrs.getD iU.val #[]).isEmpty = false := by
          rw [hiU]; cases hb : (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]).isEmpty
          · rfl
          · rw [hb] at h0; cases h0
        have hSz := (arr_ne_emp _).mp hNE; let jl : Fin (sk.sddEdgeNbrs.getD iU.val #[]).size := ⟨(sk.sddEdgeNbrs.getD iU.val #[]).size - 1, by omega⟩
        rcases hx : (sk.sddEdgeNbrs.getD iU.val #[]).getD jl.val default with ⟨du, dv, fd, fsv, fsu⟩
        have hEnd := (P3.hSddEnds u.val u.isLt (by rwa [← hiU])).2; rw [← hiU] at hEnd
        have hEnd' : du = sk.dssDeep.getD u.val 0 := by simpa only [jl, hx] using hEnd
        have hSD := hSDD_dir iU jl du dv fd fsv fsu hx; obtain ⟨a, b, c, _, _, _, _, _, _, hfv⟩ := posTri_of_dir D hSD
        exact ⟨sddF iU jl, by rw [hSD]; dsimp only [zAt]; rw [hEnd']; simp, (canonFaceType301_eq_of_types D _ a b c hfv).2.1 (hsS _) (hDz _) (hDz _)⟩
      | false =>
        have h0 := P3.hDssL u.val u.isLt; rw [hLS] at h0
        have hEmp : (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]).isEmpty = true := by
          cases hb : (sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]).isEmpty
          · rw [hb] at h0; cases h0
          · rfl
        have hE := P3.hSddEmpty u.val u.isLt hEmp; have hDP := hDSS_dir uP; dsimp only at hDP
        obtain ⟨a, b, c, _, _, _, _, _, _, hfv⟩ := posTri_of_dir D hDP
        exact ⟨dssF uP, by rw [hDP]; dsimp only [zAt, iU]; rw [hE, prev_next_mod hKpPos u.isLt]; simp, (canonFaceType301_eq_of_types D _ a b c hfv).2.2.1 (hsS _) (hsS _) (hDz _)⟩
    obtain ⟨fR, hfR⟩ := hR; obtain ⟨fL, hfL⟩ := hL; obtain ⟨fO, hfO⟩ := hDssOpp u
    have hDD := hDSS_dir u; dsimp only at hDD; obtain ⟨h01, h12, h02, _, _, _, _, _, _, hfv⟩ := posTri_of_dir D hDD
    have hf2 := (canonFaceType301_eq_of_types D (dssF u) h01 h12 h02 hfv).2.2.1 (hsS _) (hsS _) (hDz _)
    exact faceIso301_of_int D vRole odInt wiB wjB cutOpt hDD hfR.1 hfL.1 hfO.1
      (Or.inl (ShellSites_subset_interior D (hsS _))) (Or.inl (DeepSites_subset_interior D (hDz _))) (Or.inl (ShellSites_subset_interior D (hsS _)))
      (hSR iU) (hSR iN) (hZR _ (P3.hDssLt u.val u.isLt)) ⟨hf2, hf2, hf2⟩ ⟨hfR.2, hfL.2, hfO.2⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      ⟨(hDssVals u).1, (hDssVals u).2, hOdNoZ _ _ (Or.inl (hsS _)) (Or.inl (hsS _))⟩ ⟨rfl, rfl, rfl⟩
  have hSddIso (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size) :
      FaceIso301 D vRole odInt wiB wjB cutOpt (sddF i j) ((sddSymDescs (mkSkelMeta301 sk modeId) sk i.val (vsi i)).getD j.val default) := by
    have hNE : (sk.sddEdgeNbrs.getD i.val #[]).isEmpty = false := (arr_ne_emp _).mpr (Nat.zero_lt_of_lt j.isLt)
    have hNT : (sk.ears.toList.map (·.2)).contains i.val = false := Bool.eq_false_iff.mpr fun hm => by have := P3.hTipSdd i.val i.isLt hm; rw [hNE] at this; cases this
    obtain ⟨u, hu, huE⟩ := P3.hI2fSurj i.val i.isLt hNT; let uF : Fin sk.Kp := ⟨u, hu⟩
    rcases hx : (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default with ⟨du, dv, fd, fsv, fsu⟩
    have hIt := P3.hSddItem u hu j.val (by rw [huE]; exact j.isLt); dsimp only at hIt; rw [huE] at hIt; simp only [hx] at hIt
    have hSD := hSDD_dir i j du dv fd fsv fsu hx; obtain ⟨h01, h12, h02, _, _, _, _, _, _, hfv⟩ := posTri_of_dir D hSD
    have hf3 := (canonFaceType301_eq_of_types D _ h01 h12 h02 hfv).2.1 (hsS i) (hDz du) (hDz dv)
    have hOppD : ∃ fO, (z dv, z du) ∈ dirE fO ∧ canonFaceType301 D fO = fd := by
      by_cases hD1 : sk.dddEdgeNbrs.size = 1
      · have hIt0 : sk.dddEdgeNbrs[(⟨0, by omega⟩ : Fin sk.dddEdgeNbrs.size)] = (0, 1, 2, 3, 3, 3) := by simpa [Array.getD, hD1] using P3.hDDD0 hD1
        have hDD := hDDD_dir ⟨0, by omega⟩; dsimp only at hDD; rw [hIt0] at hDD; obtain ⟨a, b, c, _, _, _, _, _, _, hfv'⟩ := posTri_of_dir D hDD
        refine ⟨dddF ⟨0, by omega⟩, by rw [hDD]; rcases hIt.2.2.2.1 hD1 with h | h | h <;> (have ⟨h1, h2⟩ := Prod.mk.inj h; subst h1; subst h2; simp [z]),
          ((canonFaceType301_eq_of_types D _ a b c hfv').1 (hDz 0) (hDz 1) (hDz 2)).trans (hIt.2.2.2.2.2.1.trans (ite_eq_left hD1)).symm⟩
      · have hNoD : ∀ g, g ≠ sddF i j → g ∉ dddFaces D := fun _ _ hg => by rw [hDDD_eq] at hg; obtain ⟨x, _, _⟩ := Finset.mem_image.mp hg; have := x.isLt; have := P3.hDDDLe; omega
        obtain ⟨fO, hfe, hft⟩ := opp_deep_edge_is_sdd D (hDz du) (hDz dv) (by rw [hSD]; simp [z]) hNoD
        exact ⟨fO, hfe, hft.trans (by rw [hIt.2.2.2.2.2.1, ite_eq_right hD1])⟩
    have hOppU : ∃ fO, (sAt i, z dv) ∈ dirE fO ∧ canonFaceType301 D fO = fsv := by
      by_cases hgt : j.val > 0
      · rcases hxp : (sk.sddEdgeNbrs.getD i.val #[]).getD (j.val - 1) default with ⟨du', dv', fd', fsv', fsu'⟩
        have hItp := P3.hSddItem u hu (j.val - 1) (by rw [huE]; omega); dsimp only at hItp; rw [huE] at hItp; simp only [hxp] at hItp
        have hEqD : du' = dv := by have h := hItp.2.2.2.2.1 (by omega); rw [show j.val - 1 + 1 = j.val by omega] at h; simpa only [hx] using h
        have hSDp := hSDD_dir i ⟨j.val - 1, by omega⟩ du' dv' fd' fsv' fsu' hxp; obtain ⟨a, b, c, _, _, _, _, _, _, hfv'⟩ := posTri_of_dir D hSDp
        exact ⟨sddF i ⟨j.val - 1, by omega⟩, by rw [hSDp, hEqD]; simp [z], (canonFaceType301_eq_of_types D _ a b c hfv').2.1 (hsS _) (hDz _) (hDz _) |>.trans (by rw [hIt.2.2.2.2.2.2.1, ite_eq_left hgt])⟩
      · have hj0 : j.val = 0 := by omega
        let uP : Fin sk.Kp := ⟨(u + sk.Kp - 1) % sk.Kp, Nat.mod_lt _ hKpPos⟩
        have hEnd := (P3.hSddEnds u hu (by rwa [huE])).1; rw [huE] at hEnd; rw [hj0] at hx; rw [hx] at hEnd
        have hEnd' : dv = sk.dssDeep.getD uP.val 0 := by simpa only [uP] using hEnd
        have hDP := hDSS_dir uP; dsimp only at hDP; obtain ⟨a, b, c, _, _, _, _, _, _, hfv'⟩ := posTri_of_dir D hDP
        have hIP : (⟨sk.i2f.getD ((uP.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩ : Fin sk.K) = i := Fin.ext (by dsimp; rw [prev_next_mod hKpPos hu, huE, Nat.mod_eq_of_lt i.isLt])
        exact ⟨dssF uP, by rw [hDP, hIP, ← hEnd']; simp [z], (canonFaceType301_eq_of_types D _ a b c hfv').2.2.1 (hsS _) (hsS _) (hDz _) |>.trans (by rw [hIt.2.2.2.2.2.2.1, ite_eq_right hgt])⟩
    have hOppV : ∃ fO, (z du, sAt i) ∈ dirE fO ∧ canonFaceType301 D fO = fsu := by
      by_cases hlt : j.val + 1 < (sk.sddEdgeNbrs.getD i.val #[]).size
      · rcases hxn : (sk.sddEdgeNbrs.getD i.val #[]).getD (j.val + 1) default with ⟨du', dv', fd', fsv', fsu'⟩
        have hEqD : du = dv' := by have h := hIt.2.2.2.2.1 hlt; simpa only [hxn] using h
        have hSDn := hSDD_dir i ⟨j.val + 1, hlt⟩ du' dv' fd' fsv' fsu' hxn; obtain ⟨a, b, c, _, _, _, _, _, _, hfv'⟩ := posTri_of_dir D hSDn
        exact ⟨sddF i ⟨j.val + 1, hlt⟩, by rw [hSDn, hEqD]; simp [z], (canonFaceType301_eq_of_types D _ a b c hfv').2.1 (hsS _) (hDz _) (hDz _) |>.trans (by rw [hIt.2.2.2.2.2.2.2, ite_eq_left hlt])⟩
      · have hEnd := (P3.hSddEnds u hu (by rwa [huE])).2; rw [huE, show (sk.sddEdgeNbrs.getD i.val #[]).size - 1 = j.val by omega, hx] at hEnd
        have hDN := hDSS_dir uF; dsimp only at hDN; obtain ⟨a, b, c, _, _, _, _, _, _, hfv'⟩ := posTri_of_dir D hDN
        have hIF : (⟨sk.i2f.getD uF.val 0 % sk.K, Nat.mod_lt _ hKPos⟩ : Fin sk.K) = i := Fin.ext (by dsimp [uF]; rw [huE, Nat.mod_eq_of_lt i.isLt])
        exact ⟨dssF uF, by rw [hDN, hIF, ← hEnd]; simp [z], (canonFaceType301_eq_of_types D _ a b c hfv').2.2.1 (hsS _) (hsS _) (hDz _) |>.trans (by rw [hIt.2.2.2.2.2.2.2, ite_eq_right hlt])⟩
    obtain ⟨f0, hf0, ht0⟩ := hOppD; obtain ⟨f1, hf1, ht1⟩ := hOppU; obtain ⟨f2, hf2, ht2⟩ := hOppV
    have hG : (sk.sddEdgeNbrs.getD i.val #[])[j.val]'j.isLt = (du, dv, fd, fsv, fsu) := by
      have h : (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default = (sk.sddEdgeNbrs.getD i.val #[])[j.val]?.getD default := Array.getD_eq_getD_getElem?
      rw [Array.getElem?_eq_getElem j.isLt, Option.getD_some] at h; exact h.symm.trans hx
    have hSym : (sddSymDescs (mkSkelMeta301 sk modeId) sk i.val (vsi i)).getD j.val default =
        let v k := (mkSkelMeta301 sk modeId).dv.getD k default
        ⟨vsi i, v du, v dv, 3, fd, v du, v dv, 0, false, 0, 0, 3, fsv, v dv, vsi i, 0, 3, fsu, vsi i, v du, 0⟩ := by
      unfold sddSymDescs; rw [List.getD, List.getElem?_map, List.getElem?_eq_getElem (by simp only [Array.length_toList]; exact j.isLt)]; simp only [Array.getElem_toList, hG, Option.map_some, Option.getD_some]
    rw [hSym]; exact faceIso301_of_int D vRole odInt wiB wjB cutOpt hSD hf0 hf1 hf2
      (Or.inl (DeepSites_subset_interior D (hDz du))) (Or.inl (DeepSites_subset_interior D (hDz dv))) (Or.inl (ShellSites_subset_interior D (hsS i)))
      (hSR i) (hZR du hIt.1) (hZR dv hIt.2.1) ⟨hf3, hf3, hf3⟩ ⟨ht0, ht1, ht2⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      ⟨hOdDD _ _ (hDz du) (hDz dv), hOdSdd i hNE _ _ (Or.inr rfl), hOdSdd i hNE _ _ (Or.inl rfl)⟩ ⟨rfl, rfl, rfl⟩
  have hDDDIso (j : Fin sk.dddEdgeNbrs.size) :
      FaceIso301 D vRole odInt wiB wjB cutOpt (dddF j) ((dddSymDescs (mkSkelMeta301 sk modeId) sk).getD j.val default) := by
    have h1 : sk.dddEdgeNbrs.size = 1 := by have := P3.hDDDLe; have := j.isLt; omega
    have hj0 : j.val = 0 := by omega
    have hItem : sk.dddEdgeNbrs[j] = (0, 1, 2, 3, 3, 3) := by simpa [Array.getD, h1, hj0] using P3.hDDD0 h1
    have hDD := hDDD_dir j; dsimp only at hDD; rw [hItem] at hDD; obtain ⟨h01, h12, h02, _, _, _, _, _, _, hfv⟩ := posTri_of_dir D hDD
    have hf1 := (canonFaceType301_eq_of_types D (dddF j) h01 h12 h02 hfv).1 (hDz 0) (hDz 1) (hDz 2)
    have hOpp d0 d1 (hc : (d0, d1) = (0, 1) ∨ (d0, d1) = (1, 2) ∨ (d0, d1) = (2, 0)) : ∃ fO, (z d1, z d0) ∈ dirE fO ∧ canonFaceType301 D fO = 3 := by
      have hEx : ∃ p : Σ i : Fin sk.K, Fin (sk.sddEdgeNbrs.getD i.val #[]).size,
          let x := (sk.sddEdgeNbrs.getD p.1.val #[]).getD p.2.val default; x.1 = d1 ∧ x.2.1 = d0 := by
        by_contra hNo; push Not at hNo
        let g (p : Σ i : Fin sk.K, Fin (sk.sddEdgeNbrs.getD i.val #[]).size) := let x := (sk.sddEdgeNbrs.getD p.1.val #[]).getD p.2.val default; (x.1, x.2.1)
        have hInj : Function.Injective g := fun p1 p2 he => by
          rcases hx1 : (sk.sddEdgeNbrs.getD p1.1.val #[]).getD p1.2.val default with ⟨u1, v1, _, _, _⟩
          rcases hx2 : (sk.sddEdgeNbrs.getD p2.1.val #[]).getD p2.2.val default with ⟨u2, v2, _, _, _⟩
          simp only [g, hx1, hx2, Prod.mk.injEq] at he
          have hFE := directed_edge_unique D.normalizedCover (sddF p1.1 p1.2) (sddF p2.1 p2.2) (z u1, z v1)
            (show (z u1, z v1) ∈ dirE _ by rw [hSDD_dir p1.1 p1.2 _ _ _ _ _ hx1]; simp [z])
            (show (z u1, z v1) ∈ dirE _ by rw [hSDD_dir p2.1 p2.2 _ _ _ _ _ hx2]; simp [z, he.1, he.2])
          rcases hSDD_inj p1.1 p2.1 p1.2 p2.2 hFE with ⟨hI, hJ⟩; rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩; dsimp only at hI hJ; subst hI; exact Sigma.ext rfl (heq_of_eq (Fin.ext hJ))
        have hSub : Finset.univ.image g ⊆ ({(1, 0), (2, 1), (0, 2)} : Finset (Nat × Nat)).erase (d1, d0) := fun e hm => by
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hm; refine Finset.mem_erase.mpr ⟨fun h => hNo p ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, ?_⟩
          have hNE : (sk.sddEdgeNbrs.getD p.1.val #[]).isEmpty = false := (arr_ne_emp _).mpr (Nat.zero_lt_of_lt p.2.isLt)
          obtain ⟨u, hu, huE⟩ := P3.hI2fSurj p.1.val p.1.isLt (Bool.eq_false_iff.mpr fun hm => by have := P3.hTipSdd p.1.val p.1.isLt hm; rw [hNE] at this; cases this)
          have hIt := P3.hSddItem u hu p.2.val (by rw [huE]; exact p.2.isLt); dsimp only at hIt; rw [huE] at hIt
          rcases hx : (sk.sddEdgeNbrs.getD p.1.val #[]).getD p.2.val default with ⟨du, dv, _, _, _⟩; simp only [g, hx] at hIt ⊢
          rcases hIt.2.2.2.1 h1 with h | h | h <;> (rw [h]; decide)
        have hC1 : (Finset.univ : Finset (Σ i : Fin sk.K, Fin (sk.sddEdgeNbrs.getD i.val #[]).size)).card = 3 := by
          rw [Finset.card_univ, Fintype.card_sigma]; simp only [Fintype.card_fin]; rw [← list_range_sum_eq_finset_sum (fun i => (sk.sddEdgeNbrs.getD i #[]).size) sk.K, P3.hSddSum, ite_eq_left h1]
        have hC2 : (({(1, 0), (2, 1), (0, 2)} : Finset (Nat × Nat)).erase (d1, d0)).card = 2 := by
          rw [Finset.card_erase_of_mem (by rcases hc with h | h | h <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; decide))]; decide
        exact absurd (Finset.card_le_card hSub) (by rw [Finset.card_image_of_injective _ hInj, hC1, hC2]; omega)
      obtain ⟨⟨i, k⟩, hdu, hdv⟩ := hEx; rcases hx : (sk.sddEdgeNbrs.getD i.val #[]).getD k.val default with ⟨du, dv, fd, fsv, fsu⟩
      simp only [hx] at hdu hdv; subst hdu; subst hdv
      have hSD := hSDD_dir i k du dv fd fsv fsu hx; obtain ⟨a, b, c, _, _, _, _, _, _, hfv'⟩ := posTri_of_dir D hSD
      exact ⟨sddF i k, by rw [hSD]; simp [z], (canonFaceType301_eq_of_types D _ a b c hfv').2.1 (hsS _) (hDz _) (hDz _)⟩
    obtain ⟨f0, hf0, ht0⟩ := hOpp 1 2 (Or.inr (Or.inl rfl)); obtain ⟨f1, hf1o, ht1⟩ := hOpp 2 0 (Or.inr (Or.inr rfl)); obtain ⟨f2, hf2, ht2⟩ := hOpp 0 1 (Or.inl rfl)
    have hE0 : sk.dddEdgeNbrs[0]'(by omega) = (0, 1, 2, 3, 3, 3) := by simpa [hj0] using hItem
    rw [show (dddSymDescs (mkSkelMeta301 sk modeId) sk).getD j.val default =
        let v k := (mkSkelMeta301 sk modeId).dv.getD k default
        ⟨v 0, v 1, v 2, 1, 3, v 1, v 2, 0, false, 0, 0, 1, 3, v 2, v 0, 0, 1, 3, v 0, v 1, 0⟩ by
      simp [dddSymDescs, List.getD, h1, hj0, hE0]]
    exact faceIso301_of_int D vRole odInt wiB wjB cutOpt hDD hf0 hf1o hf2
      (Or.inl (DeepSites_subset_interior D (hDz 1))) (Or.inl (DeepSites_subset_interior D (hDz 2))) (Or.inl (DeepSites_subset_interior D (hDz 0)))
      (hZR 0 (by omega)) (hZR 1 (by omega)) (hZR 2 (by omega)) ⟨hf1, hf1, hf1⟩ ⟨ht0, ht1, ht2⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      ⟨hOdDD _ _ (hDz 1) (hDz 2), hOdDD _ _ (hDz 2) (hDz 0), hOdDD _ _ (hDz 0) (hDz 1)⟩ ⟨rfl, rfl, rfl⟩
  exact ⟨hOdAnti, hOdNoZ, hDDDIso, hSddIso, hDssIso⟩

theorem bef_idx_lt {g q : Nat} (hq : q < befEdgeCount g) : (if g = 1 then 0 else q + 1) < g := by
  by_cases h1 : g = 1
  · rw [ite_eq_left h1, h1]; decide
  · rw [ite_eq_right h1]; simp only [befEdgeCount, beq_iff_eq, h1, ↓reduceIte] at hq; split_ifs at hq <;> omega
theorem aft_pos_of_lt {g q : Nat} (hq : q < aftEdgeCount g) : 0 < g := by
  unfold aftEdgeCount at hq; split_ifs at hq <;> omega

theorem range_map_getD {β : Type*} [Inhabited β] (n i : Nat) (hi : i < n) (f : Nat → β) :
    ((List.range n).map f).getD i default = f i := by simp [List.getD, hi]

theorem link_cycle_iso_gen (D : C30) (vRole : Fin D.m → V301) (odInt : Fin D.m × Fin D.m → Int)
    (wiB wjB : Fin D.B → Int) (cutOpt : Option (Fin D.B × Int × Int))
    (meta_ : SkelMeta301) (psiMode gMode : Nat) (hgM : gMode = 1 ∨ gMode = 3)
    {M : Nat} (hM : 0 < M) (w : List Nat) (hWLen : w.length = M) (hWSum : 0 < w.sum)
    (sRing : Fin M → Fin D.m) (hsS : ∀ j, sRing j ∈ ShellSites D)
    (bOf : Nat → Fin D.B) (fIn : Fin M → D.Face) (ftIn : Fin M → Nat)
    (hFIn : ∀ j : Fin M, (sRing j, sRing ⟨(j.val + 1) % M, Nat.mod_lt _ hM⟩) ∈ dirE (fIn j) ∧ canonFaceType301 D (fIn j) = ftIn j)
    (ssoF : Fin M → D.Face)
    (hSsoDir : ∀ j : Fin M, dirE (ssoF j) = {(sRing ⟨(j.val + 1) % M, Nat.mod_lt _ hM⟩, sRing j), (sRing j, D.boundary.owner (bOf j.val)), (D.boundary.owner (bOf j.val), sRing ⟨(j.val + 1) % M, Nat.mod_lt _ hM⟩)})
    (iP iC iN : Nat → Nat) (cP cC cN : Nat → Bool) (oL oR cSc cSn : Nat → Int) (hP hC hN : Nat → Bool)
    (hLinkP : ∀ j : Fin M, let jP := (j.val + M - 1) % M; cC j.val = cN jP ∧ (cP j.val || cC j.val) = cN jP ∧ (cN jP = true → oR jP = oL j.val) ∧ hP j.val = hC jP ∧ (hP j.val = true → iP j.val = iC jP) ∧ hN jP = hC j.val ∧ (hN jP = true → iN jP = iC j.val) ∧ cSn jP = cSc j.val)
    (vsiAt : Fin M → V301) (hSR : ∀ j, vRole (sRing j) = vsiAt j)
    (hOdNoZ : ∀ a b, a ∈ ShellSites D ∨ a ∈ BoundarySites D → b ∈ ShellSites D ∨ b ∈ BoundarySites D → odInt (a, b) = 0)
    (oAAt oBAt : ∀ j : Fin M, Fin (w.getD j.val 0) → Fin D.B)
    (fanF : ∀ j : Fin M, Fin (w.getD j.val 0) → D.Face)
    (hFanD : ∀ (j : Fin M) (r : Fin (w.getD j.val 0)), dirE (fanF j r) = {(sRing j, D.boundary.owner (oAAt j r)), (D.boundary.owner (oAAt j r), D.boundary.owner (oBAt j r)), (D.boundary.owner (oBAt j r), sRing j)})
    (hOA0 : ∀ (j : Fin M) (h : 0 < w.getD j.val 0), oAAt j ⟨0, h⟩ = bOf ((j.val + M - 1) % M))
    (hOBL : ∀ (j : Fin M) (h : 0 < w.getD j.val 0), oBAt j ⟨w.getD j.val 0 - 1, by omega⟩ = bOf j.val)
    (hStepO : ∀ (j : Fin M) (r : Nat) (h : r + 1 < w.getD j.val 0), oBAt j ⟨r, by omega⟩ = oAAt j ⟨r + 1, h⟩)
    (hB0Eq : ∀ (j : Fin M), w.getD j.val 0 = 0 → bOf ((j.val + M - 1) % M) = bOf j.val)
    (psIn psOr : Nat → Bool × Nat) (mBef mAft : Nat → List (Bool × Int × Int))
    (hMBefL : ∀ j < M, (mBef j).length = befEdgeCount (w.getD j 0))
    (hMAftL : ∀ j < M, (mAft j).length = aftEdgeCount (w.getD ((j + 1) % M) 0))
    (cutV : Fin D.B → Nat) (hPsiM : psiMode = 0 ∨ psiMode = 3)
    (hCVO : ∀ j : Fin M, cutV (bOf j.val) = (psOr j.val).2)
    (hCVBef : ∀ (j : Fin M) q (hq : q < befEdgeCount (w.getD j.val 0)),
      let r : Fin (w.getD j.val 0) := ⟨if w.getD j.val 0 = 1 then 0 else q + 1, by simp only [befEdgeCount, beq_iff_eq] at hq; split_ifs at hq ⊢ <;> omega⟩
      (vertexCutFlags301 psiMode (psIn j.val) (mBef j.val)).getD q 0 = (if psiMode == 3 then cutVOf301 (cutV (oAAt j r)) else 0) ∧
      (vertexCutFlags301 psiMode (psIn j.val) (mBef j.val)).getD (q + 1) 0 = (if psiMode == 3 then cutVOf301 (cutV (oBAt j r)) else 0))
    (hCVAft : ∀ (j : Fin M) q (hq : q < aftEdgeCount (w.getD ((j.val + 1) % M) 0)),
      let jN : Fin M := ⟨(j.val + 1) % M, Nat.mod_lt _ hM⟩
      let r : Fin (w.getD jN.val 0) := ⟨0, by dsimp [jN]; unfold aftEdgeCount at hq; split_ifs at hq <;> omega⟩
      (vertexCutFlags301 psiMode (psOr j.val) (mAft j.val)).getD q 0 = (if psiMode == 3 then cutVOf301 (cutV (oAAt jN r)) else 0) ∧
      (vertexCutFlags301 psiMode (psOr j.val) (mAft j.val)).getD (q + 1) 0 = (if psiMode == 3 then cutVOf301 (cutV (oBAt jN r)) else 0))
    (hEdgeM : ∀ (j : Fin M) (r : Fin (w.getD j.val 0)),
      let mv := if w.getD j.val 0 = 1 then (mBef j.val).getD 0 default else if r.val = 0 then (mAft ((j.val + M - 1) % M)).getD 0 default else (mBef j.val).getD (r.val - 1) default
      (∃ k, oBAt j r = D.boundary.next (oAAt j r) ∧ oAAt j r = k ∧ mv = (false, wiB k, wjB k)) ∨
      (∃ kE wiC wjC, cutOpt = some (kE, wiC, wjC) ∧ oAAt j r = ownerPrev D kE ∧ oBAt j r = ownerStep D 2 (ownerPrev D kE) ∧ mv = (true, wiC, wjC)))
    (hBRoleOA : ∀ (j : Fin M) (r : Fin (w.getD j.val 0)), vRole (D.boundary.owner (oAAt j r)) =
      oWithCut301 psiMode (if r.val = 0 then linkORB301 meta_ (iC ((j.val + M - 1) % M)) (k301LocalAt w ((j.val + M - 1) % M)) (k301LocalAt w j.val) (cC ((j.val + M - 1) % M)) (cN ((j.val + M - 1) % M)) (oR ((j.val + M - 1) % M)) (hC ((j.val + M - 1) % M))
        else meta_.o3 (if hC j.val then iC j.val else 0) (if r.val - 1 > 0 then 1 else 0) (if r.val - 1 < w.getD j.val 0 - 2 then 1 else 0) (cC j.val) (cSc j.val))
        (if psiMode == 3 then cutVOf301 (cutV (oAAt j r)) else 0))
    (hBOfRole : ∀ j : Fin M, vRole (D.boundary.owner (bOf j.val)) =
      oWithCut301 psiMode (linkORB301 meta_ (iC j.val) (k301LocalAt w j.val) (k301LocalAt w ((j.val + 1) % M)) (cC j.val) (cN j.val) (oR j.val) (hC j.val))
        (if psiMode == 3 then cutVOf301 (cutV (bOf j.val)) else 0)) :
    ∀ (j : Fin M),
      let jN : Fin M := ⟨(j.val + 1) % M, Nat.mod_lt _ hM⟩
      let d := linkSymDescs meta_ psiMode gMode (iP j.val) (iC j.val) (iN j.val) (vsiAt j) (vsiAt jN)
        (k301LocalAt w j.val) (k301LocalAt w jN.val) (ftIn j) (cP j.val) (cC j.val) (cN j.val) (oL j.val) (oR j.val) (cSc j.val) (cSn j.val)
        (hP j.val) (hC j.val) (hN j.val) (psIn j.val) (psOr j.val) (mBef j.val) (mAft j.val)
      (∀ q (hq : q < d.1.length),
        FaceIso301 D vRole odInt wiB wjB cutOpt
          (if h0 : q = 0 then ssoF j
           else if hB : q - 1 < befEdgeCount (w.getD j.val 0) then fanF j ⟨if w.getD j.val 0 = 1 then 0 else q - 1 + 1, bef_idx_lt hB⟩
           else fanF jN ⟨0, aft_pos_of_lt (show q - 1 - befEdgeCount (w.getD j.val 0) < aftEdgeCount (w.getD jN.val 0) by
                                dsimp only [d, linkSymDescs] at hq
                                simp only [List.length_cons, List.length_append, linkRunDescs, List.length_map, List.length_zipIdx, List.length_zip, linkBefDesc_len, linkAftDesc_len, hMBefL j.val j.isLt, hMAftL j.val j.isLt, k301LocalAt_fst, Nat.min_self] at hq
                                have hEq : w.getD ((j.val + 1) % M) 0 = w.getD jN.val 0 := rfl; rw [hEq] at hq; omega)⟩)
          (d.1.getD q default)) ∧
      (∀ q (hq : q < befEdgeCount (w.getD j.val 0) + aftEdgeCount (w.getD jN.val 0)),
        let mv : Bool × Int × Int := if q < befEdgeCount (w.getD j.val 0) then (mBef j.val).getD q default else (mAft j.val).getD (q - befEdgeCount (w.getD j.val 0)) default
        let e := if hB : q < befEdgeCount (w.getD j.val 0) then let r : Fin (w.getD j.val 0) := ⟨if w.getD j.val 0 = 1 then 0 else q + 1, bef_idx_lt hB⟩; (oAAt j r, oBAt j r)
          else let r : Fin (w.getD jN.val 0) := ⟨0, aft_pos_of_lt (show q - befEdgeCount (w.getD j.val 0) < aftEdgeCount (w.getD jN.val 0) by omega)⟩; (oAAt jN r, oBAt jN r)
        d.2.getD q default = ⟨vRole (D.boundary.owner e.1), vRole (D.boundary.owner e.2), mv.1, mv.2.1, mv.2.2⟩) := by
  intro j jN d
  have hSsoTy (j0 : Fin M) : canonFaceType301 D (ssoF j0) = 5 := by
    have hD := hSsoDir j0; obtain ⟨a, _, _, _, _, _, _, _, _, hfv⟩ := posTri_of_dir D hD
    have hR : (ssoF j0).val = {sRing j0, D.boundary.owner (bOf j0.val), sRing ⟨(j0.val + 1) % M, Nat.mod_lt _ hM⟩} := by rw [hfv]; ext x; simp [or_comm, or_left_comm]
    exact (canonFaceType301_eq_of_types D _ (fun h => (site_not_others D).2.1 (hsS _) |>.2 (h ▸ D.boundary.owner_boundary _))
      (fun h => (site_not_others D).2.1 (hsS _) |>.2 (h.symm ▸ D.boundary.owner_boundary _)) a.symm hR).2.2.2.2.1 (hsS _) (D.boundary.owner_boundary _) (hsS _)
  have hFanTy (j0 : Fin M) (r0 : Fin (w.getD j0.val 0)) : canonFaceType301 D (fanF j0 r0) = 4 := by
    have hD := hFanD j0 r0; obtain ⟨a, b, c, _, _, _, _, _, _, hfv⟩ := posTri_of_dir D hD
    exact (canonFaceType301_eq_of_types D _ a b c hfv).2.2.2.2.2 (hsS _) (D.boundary.owner_boundary _) (D.boundary.owner_boundary _)
  have hFaceOf (s : Fin D.m) (vsi : V301) (oA oB : Fin D.B) (f f1 f2 : D.Face) (ft1 ft2 : Nat) (oa ob : V301) (mv : Bool × Int × Int)
      (hs : s ∈ ShellSites D) (hD : dirE f = {(s, D.boundary.owner oA), (D.boundary.owner oA, D.boundary.owner oB), (D.boundary.owner oB, s)})
      (h1 : (s, D.boundary.owner oB) ∈ dirE f1 ∧ canonFaceType301 D f1 = ft1) (h2 : (D.boundary.owner oA, s) ∈ dirE f2 ∧ canonFaceType301 D f2 = ft2)
      (hr0 : vRole s = vsi) (hr1 : vRole (D.boundary.owner oA) = oa) (hr2 : vRole (D.boundary.owner oB) = ob)
      (hE : (∃ k, oB = D.boundary.next oA ∧ oA = k ∧ mv = (false, wiB k, wjB k)) ∨
            (∃ kE wiC wjC, cutOpt = some (kE, wiC, wjC) ∧ oA = ownerPrev D kE ∧ oB = ownerStep D 2 (ownerPrev D kE) ∧ mv = (true, wiC, wjC))) :
      FaceIso301 D vRole odInt wiB wjB cutOpt f ⟨vsi, oa, ob, 4, 0, oa, ob, 0, mv.1, mv.2.1, mv.2.2, 4, ft1, ob, vsi, 0, 4, ft2, vsi, oa, 0⟩ := by
    rcases hE with ⟨k, rfl, rfl, hm⟩ | ⟨kE, wiC, wjC, hc, rfl, rfl, hm⟩
    · exact faceIso301_of_bnd D vRole odInt wiB wjB cutOpt hs hD h1.1 h2.1 hr0 hr1 hr2 ⟨h1.2, h2.2⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ⟨rfl, rfl, rfl⟩ (by rw [hm]; exact ⟨rfl, rfl, rfl⟩)
        (hOdNoZ _ _ (Or.inr (D.boundary.owner_boundary _)) (Or.inl hs)) (hOdNoZ _ _ (Or.inl hs) (Or.inr (D.boundary.owner_boundary _)))
    · subst hc; exact faceIso301_of_cut D vRole odInt wiB wjB kE wiC wjC hs hD h1.1 h2.1 hr0 hr1 hr2 ⟨h1.2, h2.2⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ⟨rfl, rfl, rfl⟩ (by rw [hm]; exact ⟨rfl, rfl, rfl⟩)
        (hOdNoZ _ _ (Or.inr (D.boundary.owner_boundary _)) (Or.inl hs)) (hOdNoZ _ _ (Or.inl hs) (Or.inr (D.boundary.owner_boundary _)))
  dsimp only [d, linkSymDescs]
  set oRB := linkORB301 meta_ (iC j.val) (k301LocalAt w j.val) (k301LocalAt w jN.val) (cC j.val) (cN j.val) (oR j.val) (hC j.val)
  set bd := linkBefDesc301 meta_ gMode (iP j.val) (iC j.val) (vsiAt j) (k301LocalAt w j.val) oRB (cP j.val) (cC j.val) (oL j.val) (cSc j.val) (hP j.val) (hC j.val)
  set ad := linkAftDesc301 meta_ (iN j.val) (vsiAt jN) (k301LocalAt w jN.val) oRB (cN j.val) (cSn j.val) (hN j.val)
  set cvB := vertexCutFlags301 psiMode (psIn j.val) (mBef j.val); set cvA := vertexCutFlags301 psiMode (psOr j.val) (mAft j.val)
  have hBL : bd.length = befEdgeCount (w.getD j.val 0) := by rw [linkBefDesc_len, k301LocalAt_fst]
  have hAL : ad.length = aftEdgeCount (w.getD jN.val 0) := by rw [linkAftDesc_len, k301LocalAt_fst]
  have hFBL1 : (linkRunDescs psiMode bd (mBef j.val) cvB).1.length = befEdgeCount (w.getD j.val 0) := by simp only [linkRunDescs, List.length_map, List.length_zipIdx, List.length_zip, hBL, hMBefL j.val j.isLt, Nat.min_self]
  have hFBL2 : (linkRunDescs psiMode bd (mBef j.val) cvB).2.length = befEdgeCount (w.getD j.val 0) := by simp only [linkRunDescs, List.length_map, List.length_zipIdx, List.length_zip, hBL, hMBefL j.val j.isLt, Nat.min_self]
  have hFAL1 : (linkRunDescs psiMode ad (mAft j.val) cvA).1.length = aftEdgeCount (w.getD jN.val 0) := by
    have hM' : (mAft j.val).length = aftEdgeCount (w.getD jN.val 0) := hMAftL j.val j.isLt
    simp only [linkRunDescs, List.length_map, List.length_zipIdx, List.length_zip, hAL, hM', Nat.min_self]
  have hBefSpec q' (hq' : q' < befEdgeCount (w.getD j.val 0)) :
      let r : Fin (w.getD j.val 0) := ⟨if w.getD j.val 0 = 1 then 0 else q' + 1, bef_idx_lt hq'⟩
      vRole (D.boundary.owner (oAAt j r)) = oWithCut301 psiMode (bd.getD q' default).2.1 (cvB.getD q' 0) ∧
      vRole (D.boundary.owner (oBAt j r)) = oWithCut301 psiMode (bd.getD q' default).2.2.1 (cvB.getD (q' + 1) 0) ∧
      (bd.getD q' default).1 = vsiAt j ∧
      (bd.getD q' default).2.2.2 = (if r.val + 1 < w.getD j.val 0 then 4 else 5, if r.val = 0 then 5 else 4) := by
    intro r; have hCV := hCVBef j q' hq'; dsimp only at hCV; have hLP := hLinkP j
    have hSt := k301LocalAt_step hWSum (i := (j.val + M - 1) % M) (by rw [hWLen]; exact Nat.mod_lt _ hM)
    rw [hWLen, prev_next_mod hM j.isLt] at hSt
    by_cases h1 : w.getD j.val 0 = 1
    · have hq0 : q' = 0 := by rw [h1] at hq'; change q' < 1 at hq'; omega
      have hr0 : r.val = 0 := ite_eq_left h1
      have hOLB := linkORB_eq_oLB_gen meta_ (iC ((j.val + M - 1) % M)) hSt (by rw [k301LocalAt_fst]; exact h1) (cC ((j.val + M - 1) % M)) (cN ((j.val + M - 1) % M)) (oL j.val) (oR ((j.val + M - 1) % M)) (hC ((j.val + M - 1) % M)) hLP.2.2.1
      have hBD : bd.getD q' default = (vsiAt j, if (k301LocalAt w j.val).2 ≤ 1 then meta_.o4 (if hP j.val then iP j.val else 0) (Int.ofNat (k301LocalAt w j.val).2) 0 (cP j.val || cC j.val) (oL j.val) else meta_.oWide (Int.ofNat ((k301LocalAt w j.val).2 - 2)) 0, oRB, 5, 5) := by
        have hF1 : (k301LocalAt w j.val).1 = 1 := by rw [k301LocalAt_fst, h1]
        cases hS : k301LocalAt w j.val with | mk g t =>
        rw [hS] at hF1; dsimp only at hF1; subst hF1
        dsimp only [bd]; unfold linkBefDesc301; rw [hS, hq0]; rcases hgM with rfl | rfl <;> rfl
      refine ⟨?_, ?_, by rw [hBD], by rw [hBD, hr0, h1]; rfl⟩
      · rw [hBRoleOA j r, hCV.1, hBD, ite_eq_left hr0]
        rw [hOLB, hLP.2.1, hLP.2.2.2.1]; congr 1; split_ifs with hLe hHi <;> try rfl
        rw [hLP.2.2.2.2.1 (hLP.2.2.2.1.trans hHi)]
      · have hRFin : r = ⟨w.getD j.val 0 - 1, by omega⟩ := Fin.ext (by dsimp only; rw [hr0, h1])
        have hOB : oBAt j r = bOf j.val := by rw [hRFin]; exact hOBL j (by omega)
        rw [hOB, hBOfRole j, hCV.2, hBD]
        have hCVR : cutV (oBAt j ⟨if w.getD j.val 0 = 1 then 0 else q' + 1, bef_idx_lt hq'⟩) = (psOr j.val).2 := by
          change cutV (oBAt j r) = _; rw [hOB, hCVO j]
        rw [hCVO j, hCVR]
    · have h2 : 2 ≤ w.getD j.val 0 := by cases hg : w.getD j.val 0 with | zero => rw [hg] at hq'; exact absurd hq' (Nat.not_lt_zero _) | succ k => cases k with | zero => exact absurd hg h1 | succ m => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))
      have hrv : r.val = q' + 1 := ite_eq_right h1
      have hqLt : q' < w.getD j.val 0 - 1 := by
        have hEq : befEdgeCount (w.getD j.val 0) = w.getD j.val 0 - 1 := by simp only [befEdgeCount, beq_iff_eq, h1, h2, ↓reduceIte]
        rwa [← hEq]
      have hBD : bd.getD q' default = if q' < w.getD j.val 0 - 2 then
          (vsiAt j, meta_.o3 (if hC j.val then iC j.val else 0) (if q' > 0 then 1 else 0) 1 (cC j.val) (cSc j.val),
           meta_.o3 (if hC j.val then iC j.val else 0) 1 (if q' + 1 < w.getD j.val 0 - 2 then 1 else 0) (cC j.val) (cSc j.val), 4, 4)
        else (vsiAt j, meta_.o3 (if hC j.val then iC j.val else 0) (if q' > 0 then 1 else 0) 0 (cC j.val) (cSc j.val), oRB, 5, 4) := by
        have hF1 : (k301LocalAt w j.val).1 = w.getD j.val 0 := k301LocalAt_fst w j.val
        cases hS : k301LocalAt w j.val with | mk g t =>
        rw [hS] at hF1; dsimp only at hF1; subst hF1
        dsimp only [bd]; unfold linkBefDesc301; rw [hS]; simp only [beq_false_of_ne h1, h2, ↓reduceIte, Bool.false_eq_true]
        by_cases hI : q' < w.getD j.val 0 - 2
        · rw [ite_eq_left hI, List.getD, List.getElem?_append_left (by simp; exact hI)]
          change ((List.range (w.getD j.val 0 - 2)).map _).getD q' default = _
          rw [range_map_getD _ _ hI]
          simp only [Nat.add_sub_cancel]
          rw [range_map_getD _ _ (by omega : q' < w.getD j.val 0 - 1), range_map_getD _ _ (by omega : q' + 1 < w.getD j.val 0 - 1)]
          simp only [Nat.succ_pos, ↓reduceIte, hI]
        · have hQ : q' = w.getD j.val 0 - 2 := by omega
          rw [ite_eq_right hI, List.getD, List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
          simp only [List.length_map, List.length_range, hQ, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [range_map_getD _ _ (by omega : w.getD j.val 0 - 2 < w.getD j.val 0 - 1)]
          simp only [lt_irrefl, ↓reduceIte]
      refine ⟨?_, ?_, by rw [hBD]; split_ifs <;> rfl, ?_⟩
      · rw [hBRoleOA j r, hCV.1, hBD, ite_eq_right (by omega : r.val ≠ 0), hrv, Nat.add_sub_cancel]
        by_cases hI : q' < w.getD j.val 0 - 2
        · rw [ite_eq_left hI, ite_eq_left hI]
        · rw [ite_eq_right hI, ite_eq_right hI]
      · by_cases hI : q' < w.getD j.val 0 - 2
        · have hL : r.val + 1 < w.getD j.val 0 := by omega
          rw [hStepO j r.val hL, hBRoleOA j ⟨r.val + 1, hL⟩, hCV.2, hBD, ite_eq_right (by omega : r.val + 1 ≠ 0), ite_eq_left hI]
          simp only [hrv, Nat.add_sub_cancel, Nat.succ_pos, ↓reduceIte]
          congr 1; refine congrArg (fun x => if (psiMode == 3) = true then cutVOf301 (cutV x) else 0) ?_
          calc oAAt j ⟨q' + 1 + 1, by omega⟩ = oAAt j ⟨r.val + 1, hL⟩ := congrArg (oAAt j) (Fin.ext (show q' + 1 + 1 = r.val + 1 from congrArg (· + 1) hrv.symm))
            _ = oBAt j r := (hStepO j r.val hL).symm
        · have hQ : q' = w.getD j.val 0 - 2 := by omega
          have hR : r = ⟨w.getD j.val 0 - 1, by omega⟩ := Fin.ext (hrv.trans (by dsimp [List.getD] at hQ h2 ⊢; omega))
          rw [hR, hOBL j (by omega), hBOfRole j, hCV.2, hBD, ite_eq_right hI]
          change oWithCut301 psiMode oRB (if (psiMode == 3) = true then cutVOf301 (cutV (bOf j.val)) else 0) = oWithCut301 psiMode oRB (if (psiMode == 3) = true then cutVOf301 (cutV (oBAt j r)) else 0)
          rw [hR, hOBL j (by omega)]
      · rw [hBD, hrv]; by_cases hI : q' < w.getD j.val 0 - 2
        · rw [ite_eq_left hI, ite_eq_left (by omega : q' + 1 + 1 < w.getD j.val 0), ite_eq_right (Nat.succ_ne_zero q')]
        · rw [ite_eq_right hI, ite_eq_right (by omega : ¬(q' + 1 + 1 < w.getD j.val 0)), ite_eq_right (Nat.succ_ne_zero q')]
  have hAftSpec q' (hq' : q' < aftEdgeCount (w.getD jN.val 0)) :
      let r : Fin (w.getD jN.val 0) := ⟨0, aft_pos_of_lt hq'⟩
      vRole (D.boundary.owner (oAAt jN r)) = oWithCut301 psiMode (ad.getD q' default).2.1 (cvA.getD q' 0) ∧
      vRole (D.boundary.owner (oBAt jN r)) = oWithCut301 psiMode (ad.getD q' default).2.2.1 (cvA.getD (q' + 1) 0) ∧
      (ad.getD q' default).1 = vsiAt jN ∧ (ad.getD q' default).2.2.2 = (4, 5) := by
    intro r; have hGe2 : 2 ≤ w.getD jN.val 0 := by by_contra h; rw [aftEdgeCount, ite_eq_right (by omega : ¬(2 ≤ w.getD jN.val 0))] at hq'; omega
    have hQ0 : q' = 0 := by simp only [aftEdgeCount, hGe2, ↓reduceIte] at hq'; omega
    have hAD : ad.getD q' default = (vsiAt jN, oRB, meta_.o3 (if hN j.val then iN j.val else 0) 0 (if w.getD jN.val 0 ≥ 3 then 1 else 0) (cN j.val) (cSn j.val), 4, 5) := by
      have hF1 : (k301LocalAt w jN.val).1 = w.getD jN.val 0 := k301LocalAt_fst w jN.val
      cases hS : k301LocalAt w jN.val with | mk g t =>
      rw [hS] at hF1; dsimp only at hF1; subst hF1
      dsimp only [ad]; unfold linkAftDesc301; rw [hS]; dsimp only; rw [hQ0, ite_eq_left (by omega : w.getD jN.val 0 ≥ 2)]; rfl
    have hCV := hCVAft j q' hq'; dsimp only at hCV; have hLP := hLinkP jN
    have hP : (jN.val + M - 1) % M = j.val := (pred_mod_eq hM (a := j.val)).trans (Nat.mod_eq_of_lt j.isLt)
    dsimp only at hLP; rw [hP] at hLP
    refine ⟨?_, ?_, by rw [hAD], by rw [hAD]⟩
    · rw [hOA0 jN (by omega), hP, hBOfRole j, hCV.1, hAD]; congr 1
      change _ = (if (psiMode == 3) = true then cutVOf301 (cutV (oAAt jN ⟨0, aft_pos_of_lt hq'⟩)) else 0)
      rw [hOA0 jN (by omega), hP]
    · rw [hStepO jN 0 (by omega), hBRoleOA jN ⟨1, by omega⟩, hCV.2, hAD, ite_eq_right (by omega : (1 : Nat) ≠ 0)]
      dsimp only; rw [Nat.sub_self, hLP.1, ← hLP.2.2.2.2.2.1, ← hLP.2.2.2.2.2.2.2]
      rw [show (if 0 < w.getD jN.val 0 - 2 then (1 : Int) else 0) = (if w.getD jN.val 0 ≥ 3 then 1 else 0) by split_ifs <;> omega]
      rw [show (if hN j.val = true then iC jN.val else 0) = (if hN j.val = true then iN j.val else 0) by
        by_cases hn : hN j.val = true
        · rw [ite_eq_left hn, ite_eq_left hn, (hLP.2.2.2.2.2.2.1 hn).symm]
        · rw [ite_eq_right hn, ite_eq_right hn]]
      congr 1; exact congrArg (fun x => if (psiMode == 3) = true then cutVOf301 (cutV x) else 0) (hStepO jN 0 (by omega)).symm
  constructor
  · intro q hq; by_cases h0 : q = 0
    · subst h0; simp only [↓reduceDIte, List.getD, List.getElem?_cons_zero, Option.getD_some]
      have hRot : dirE (ssoF j) = {(sRing j, D.boundary.owner (bOf j.val)), (D.boundary.owner (bOf j.val), sRing jN), (sRing jN, sRing j)} := by
        rw [hSsoDir j]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h),
               fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩
      have hSsoR : ∃ fR, (D.boundary.owner (bOf j.val), sRing j) ∈ dirE fR ∧ canonFaceType301 D fR = if (k301LocalAt w j.val).1 ≥ 1 then 4 else 5 := by
        rw [k301LocalAt_fst]; by_cases h1 : w.getD j.val 0 ≥ 1
        · let rL : Fin (w.getD j.val 0) := ⟨w.getD j.val 0 - 1, by omega⟩; exact ⟨fanF j rL, by have hD := hFanD j rL; rw [hOBL j (by omega)] at hD; rw [hD]; simp, (hFanTy j rL).trans (ite_eq_left h1).symm⟩
        · let jP : Fin M := ⟨(j.val + M - 1) % M, Nat.mod_lt _ hM⟩; have hD := hSsoDir jP; have hJeq : (⟨(jP.val + 1) % M, Nat.mod_lt _ hM⟩ : Fin M) = j := Fin.ext (prev_next_mod hM j.isLt); rw [hJeq] at hD; exact ⟨ssoF jP, by rw [hD, show bOf jP.val = bOf j.val from hB0Eq j (by omega)]; simp, (hSsoTy jP).trans (ite_eq_right h1).symm⟩
      have hSsoL : ∃ fL, (sRing jN, D.boundary.owner (bOf j.val)) ∈ dirE fL ∧ canonFaceType301 D fL = if (k301LocalAt w jN.val).1 ≥ 1 then 4 else 5 := by
        rw [k301LocalAt_fst]; by_cases h1 : w.getD jN.val 0 ≥ 1
        · let r0 : Fin (w.getD jN.val 0) := ⟨0, by omega⟩; exact ⟨fanF jN r0, by have hD := hFanD jN r0; rw [hOA0 jN (by omega), show (jN.val + M - 1) % M = j.val from (pred_mod_eq hM (a := j.val)).trans (Nat.mod_eq_of_lt j.isLt)] at hD; rw [hD]; simp, (hFanTy jN r0).trans (ite_eq_left h1).symm⟩
        · have hD := hSsoDir jN; rw [← hB0Eq jN (by omega), show (jN.val + M - 1) % M = j.val from (pred_mod_eq hM (a := j.val)).trans (Nat.mod_eq_of_lt j.isLt)] at hD; exact ⟨ssoF jN, by rw [hD]; simp, (hSsoTy jN).trans (ite_eq_right h1).symm⟩
      obtain ⟨fR, hfR⟩ := hSsoR; obtain ⟨fL, hfL⟩ := hSsoL
      have hB0 : vRole (D.boundary.owner (bOf j.val)) = oWithCut301 psiMode oRB (cutVOf301 (psOr j.val).2) := by
        rw [hBOfRole j, hCVO j]; rcases hPsiM with rfl | rfl <;> simp only [oWithCut301, show ((0 : Nat) == 3) = false from rfl, show ((3 : Nat) == 3) = true from rfl, Bool.false_eq_true, ↓reduceIte, oRB, jN]
      exact faceIso301_of_int D vRole odInt wiB wjB cutOpt hRot hfL.1 (hFIn j).1 hfR.1
        (Or.inr (ShellSites_subset_interior D (hsS jN))) (Or.inl (ShellSites_subset_interior D (hsS jN))) (Or.inl (ShellSites_subset_interior D (hsS j)))
        (hSR j) hB0 (hSR jN) ⟨hSsoTy j, hSsoTy j, hSsoTy j⟩ ⟨hfL.2, (hFIn j).2, hfR.2⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        ⟨hOdNoZ _ _ (Or.inr (D.boundary.owner_boundary _)) (Or.inl (hsS jN)), hOdNoZ _ _ (Or.inl (hsS jN)) (Or.inl (hsS j)), hOdNoZ _ _ (Or.inl (hsS j)) (Or.inr (D.boundary.owner_boundary _))⟩ ⟨rfl, rfl, rfl⟩
    · cases q with | zero => exact absurd rfl h0 | succ q1 =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, List.getD, List.getElem?_cons_succ]
      by_cases hB : q1 < befEdgeCount (w.getD j.val 0)
      · rw [List.getElem?_append_left (by rw [hFBL1]; exact hB), dite_eq_left (show q1 < befEdgeCount (w[j.val]?.getD 0) from hB)]
        have hG := (linkRunDescs_getD psiMode bd (mBef j.val) cvB (by rw [hBL]; exact hB) (by rw [hMBefL j.val j.isLt]; exact hB)).1
        have hSp := hBefSpec q1 hB; dsimp only at hSp
        let r : Fin (w.getD j.val 0) := ⟨if w.getD j.val 0 = 1 then 0 else q1 + 1, bef_idx_lt hB⟩
        have hOpp1 : ∃ f1, (sRing j, D.boundary.owner (oBAt j r)) ∈ dirE f1 ∧ canonFaceType301 D f1 = if r.val + 1 < w.getD j.val 0 then 4 else 5 := by
          by_cases hlt : r.val + 1 < w.getD j.val 0
          · have hDn := hFanD j ⟨r.val + 1, hlt⟩; rw [← hStepO j r.val hlt] at hDn; exact ⟨fanF j ⟨r.val + 1, hlt⟩, by rw [hDn]; simp, (hFanTy j _).trans (ite_eq_left hlt).symm⟩
          · have hRLt : r.val < w.getD j.val 0 := r.isLt
            have hR : r = ⟨w.getD j.val 0 - 1, by omega⟩ := Fin.ext (by dsimp [r, befEdgeCount] at hlt hB ⊢; split_ifs at hlt hB ⊢ <;> omega)
            rw [hR, hOBL j (by omega)]; exact ⟨ssoF j, by rw [hSsoDir j]; simp, by simp [hSsoTy j]; omega⟩
        have hOpp2 : ∃ f2, (D.boundary.owner (oAAt j r), sRing j) ∈ dirE f2 ∧ canonFaceType301 D f2 = if r.val = 0 then 5 else 4 := by
          by_cases hr0 : r.val = 0
          · have hRLt : r.val < w.getD j.val 0 := r.isLt
            have hR : r = ⟨0, by omega⟩ := Fin.ext hr0; rw [hR, hOA0 j (by omega)]
            let jP : Fin M := ⟨(j.val + M - 1) % M, Nat.mod_lt _ hM⟩; have hDs := hSsoDir jP; have hJeq : (⟨(jP.val + 1) % M, Nat.mod_lt _ hM⟩ : Fin M) = j := Fin.ext (prev_next_mod hM j.isLt); rw [hJeq] at hDs
            exact ⟨ssoF jP, by rw [hDs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), by simp [hSsoTy jP]⟩
          · have hRLt : r.val < w.getD j.val 0 := r.isLt
            have hDp := hFanD j ⟨r.val - 1, by omega⟩
            have hStep : oBAt j ⟨r.val - 1, by omega⟩ = oAAt j r := (hStepO j (r.val - 1) (by omega)).trans (congrArg (oAAt j) (Fin.ext (by dsimp; omega)))
            rw [hStep] at hDp
            exact ⟨fanF j ⟨r.val - 1, by omega⟩, by rw [hDp]; simp, (hFanTy j _).trans (ite_eq_right hr0).symm⟩
        obtain ⟨f1, hf1⟩ := hOpp1; obtain ⟨f2, hf2⟩ := hOpp2
        have hEm := hEdgeM j r; dsimp only at hEm
        rw [show (if w.getD j.val 0 = 1 then (mBef j.val).getD 0 default else if r.val = 0 then (mAft ((j.val + M - 1) % M)).getD 0 default else (mBef j.val).getD (r.val - 1) default) = (mBef j.val).getD q1 default by
          by_cases h1 : w.getD j.val 0 = 1 <;> [ (rw [ite_eq_left h1, show q1 = 0 by rw [h1] at hB; change q1 < 1 at hB; omega]) ; (rw [ite_eq_right h1, ite_eq_right (by dsimp [r]; rw [ite_eq_right h1]; omega)]; congr 1; dsimp [r]; rw [ite_eq_right h1]; omega) ]] at hEm
        rw [show ((linkRunDescs psiMode bd (mBef j.val) cvB).1[q1]?).getD default = (linkRunDescs psiMode bd (mBef j.val) cvB).1.getD q1 default from rfl, hG]
        rw [show bd.getD q1 default = bd[q1]'(by rw [hBL]; exact hB) from List.getD_eq_getElem _ _ _] at hSp
        rw [show (mBef j.val).getD q1 default = (mBef j.val)[q1]'(by rw [hMBefL j.val j.isLt]; exact hB) from List.getD_eq_getElem _ _ _] at hEm
        simp only [List.get_eq_getElem] at ⊢
        rw [hSp.2.2.1, show _ = (if r.val + 1 < w.getD j.val 0 then 4 else 5) from congrArg Prod.fst hSp.2.2.2, show _ = (if r.val = 0 then 5 else 4) from congrArg Prod.snd hSp.2.2.2]
        exact hFaceOf (sRing j) (vsiAt j) (oAAt j r) (oBAt j r) (fanF j r) f1 f2 _ _ _ _ _ (hsS j) (hFanD j r) hf1 hf2 (hSR j) hSp.1 hSp.2.1 hEm
      · have hA : q1 - befEdgeCount (w.getD j.val 0) < aftEdgeCount (w.getD jN.val 0) := by
          change q1 + 1 < (_ :: ((linkRunDescs psiMode bd (mBef j.val) cvB).1 ++ (linkRunDescs psiMode ad (mAft j.val) cvA).1)).length at hq
          simp only [List.length_cons, List.length_append, hFBL1, hFAL1] at hq; omega
        have hGe2 : 2 ≤ w.getD jN.val 0 := by by_contra h; rw [aftEdgeCount, ite_eq_right (by omega : ¬(2 ≤ w.getD jN.val 0))] at hA; omega
        have hQ0 : q1 - befEdgeCount (w.getD j.val 0) = 0 := by simp only [aftEdgeCount, hGe2, ↓reduceIte] at hA; omega
        let r0 : Fin (w.getD jN.val 0) := ⟨0, by omega⟩
        rw [List.getElem?_append_right (by rw [hFBL1]; omega), hFBL1, dite_eq_right (show ¬(q1 < befEdgeCount (w[j.val]?.getD 0)) from hB)]
        have hG := (linkRunDescs_getD psiMode ad (mAft j.val) cvA (by rw [hAL]; exact hA) (by rw [hMAftL j.val j.isLt]; exact hA)).1
        have hSp := hAftSpec _ hA; dsimp only at hSp
        have hOA := hOA0 jN (by omega); rw [show (jN.val + M - 1) % M = j.val from (pred_mod_eq hM (a := j.val)).trans (Nat.mod_eq_of_lt j.isLt)] at hOA
        have hDn := hFanD jN ⟨1, by omega⟩; rw [← hStepO jN 0 (by omega)] at hDn
        have hEm := hEdgeM jN r0; dsimp only at hEm
        rw [ite_eq_right (by omega : w.getD jN.val 0 ≠ 1), ite_eq_left rfl, show (jN.val + M - 1) % M = j.val from (pred_mod_eq hM (a := j.val)).trans (Nat.mod_eq_of_lt j.isLt), ← hQ0] at hEm
        rw [show ((linkRunDescs psiMode ad (mAft j.val) cvA).1[q1 - befEdgeCount (w.getD j.val 0)]?).getD default = (linkRunDescs psiMode ad (mAft j.val) cvA).1.getD (q1 - befEdgeCount (w.getD j.val 0)) default from rfl, hG]
        rw [show ad.getD (q1 - befEdgeCount (w.getD j.val 0)) default = ad[q1 - befEdgeCount (w.getD j.val 0)]'(by rw [hAL]; exact hA) from List.getD_eq_getElem _ _ _] at hSp
        rw [show (mAft j.val).getD (q1 - befEdgeCount (w.getD j.val 0)) default = (mAft j.val)[q1 - befEdgeCount (w.getD j.val 0)]'(by rw [hMAftL j.val j.isLt]; exact hA) from List.getD_eq_getElem _ _ _] at hEm
        simp only [List.get_eq_getElem] at ⊢
        rw [hSp.2.2.1, show _ = 4 from congrArg Prod.fst hSp.2.2.2, show _ = 5 from congrArg Prod.snd hSp.2.2.2]
        exact hFaceOf (sRing jN) (vsiAt jN) (oAAt jN r0) (oBAt jN r0) (fanF jN r0) (fanF jN ⟨1, by omega⟩) (ssoF j) 4 5 _ _ _ (hsS jN) (hFanD jN r0)
          ⟨by rw [hDn]; exact Finset.mem_insert_self _ _, hFanTy jN _⟩
          ⟨by rw [hSsoDir j, ← hOA]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hSsoTy j⟩ (hSR jN) hSp.1 hSp.2.1 hEm
  · intro q hq; by_cases hB : q < befEdgeCount (w.getD j.val 0)
    · rw [ite_eq_left hB, dite_eq_left hB, List.getD, List.getElem?_append_left (by rw [hFBL2]; exact hB)]
      have hG := (linkRunDescs_getD psiMode bd (mBef j.val) cvB (by rw [hBL]; exact hB) (by rw [hMBefL j.val j.isLt]; exact hB)).2
      have hSp := hBefSpec q hB; dsimp only at hSp
      rw [show ((linkRunDescs psiMode bd (mBef j.val) cvB).2[q]?).getD default = (linkRunDescs psiMode bd (mBef j.val) cvB).2.getD q default from rfl, hG]
      rw [show bd.getD q default = bd[q]'(by rw [hBL]; exact hB) from List.getD_eq_getElem _ _ _] at hSp
      rw [show (mBef j.val).getD q default = (mBef j.val)[q]'(by rw [hMBefL j.val j.isLt]; exact hB) from List.getD_eq_getElem _ _ _]
      simp only [List.get_eq_getElem] at ⊢
      rw [hSp.1, hSp.2.1]
    · have hA : q - befEdgeCount (w.getD j.val 0) < aftEdgeCount (w.getD jN.val 0) := by omega
      rw [ite_eq_right hB, dite_eq_right hB, List.getD, List.getElem?_append_right (by rw [hFBL2]; omega), hFBL2]
      have hG := (linkRunDescs_getD psiMode ad (mAft j.val) cvA (by rw [hAL]; exact hA) (by rw [hMAftL j.val j.isLt]; exact hA)).2
      have hSp := hAftSpec _ hA; dsimp only at hSp
      rw [show ((linkRunDescs psiMode ad (mAft j.val) cvA).2[q - befEdgeCount (w.getD j.val 0)]?).getD default = (linkRunDescs psiMode ad (mAft j.val) cvA).2.getD (q - befEdgeCount (w.getD j.val 0)) default from rfl, hG]
      rw [show ad.getD (q - befEdgeCount (w.getD j.val 0)) default = ad[q - befEdgeCount (w.getD j.val 0)]'(by rw [hAL]; exact hA) from List.getD_eq_getElem _ _ _] at hSp
      rw [show (mAft j.val).getD (q - befEdgeCount (w.getD j.val 0)) default = (mAft j.val)[q - befEdgeCount (w.getD j.val 0)]'(by rw [hMAftL j.val j.isLt]; exact hA) from List.getD_eq_getElem _ _ _]
      simp only [List.get_eq_getElem] at ⊢
      rw [hSp.1, hSp.2.1]


/-! ### Section 6: `ord_cycle_iso_core` and `{Clean,Cap,Excised}Skel301Iso` Constructors -/

theorem sso_inj_of_dir {D : C30} {M : Nat} (hM : 0 < M) (sRing : Fin M → Fin D.m)
    (hsS : ∀ j, sRing j ∈ ShellSites D) (hsInj : Function.Injective sRing)
    (bOf : Nat → Fin D.B) (ssoF : Fin M → D.Face)
    (hSsoDir : ∀ j : Fin M, dirE (ssoF j) =
      {(sRing ⟨(j.val + 1) % M, Nat.mod_lt _ hM⟩, sRing j), (sRing j, D.boundary.owner (bOf j.val)),
       (D.boundary.owner (bOf j.val), sRing ⟨(j.val + 1) % M, Nat.mod_lt _ hM⟩)}) :
    Function.Injective ssoF := by
  intro j1 j2 h
  have h1 : (sRing j1, D.boundary.owner (bOf j1.val)) ∈ dirE (ssoF j2) := by
    rw [← h, hSsoDir j1]; simp
  rw [hSsoDir j2] at h1; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1
  rcases h1 with ⟨_, hB⟩ | ⟨hs, _⟩ | ⟨hB, _⟩
  · exact absurd (hB ▸ D.boundary.owner_boundary _) ((site_not_others D).2.1 (hsS j2)).2
  · exact hsInj hs
  · exact absurd (hB ▸ D.boundary.owner_boundary _) ((site_not_others D).2.1 (hsS j1)).2

theorem ddd_card_eq_size {sk : Skel301} {modeId : Nat} (P3 : Skel301D3Props sk modeId)
    {D : C30} (dddF : Fin sk.dddEdgeNbrs.size → D.Face) (hEq : dddFaces D = Finset.univ.image dddF) :
    (dddFaces D).card = sk.dddEdgeNbrs.size := by
  have hLe := P3.hDDDLe
  by_cases h1 : sk.dddEdgeNbrs.size = 1
  · rw [hEq, Finset.card_image_of_injective _ (fun a b _ => Fin.ext (by omega)), Finset.card_fin]
  · have h0 : sk.dddEdgeNbrs.size = 0 := by omega
    rw [hEq, Finset.card_image_of_injective _ (fun a b _ => Fin.ext (by omega)), Finset.card_fin]

theorem step_sdd_sum_rot {sk : Skel301} {modeId : Nat} (P3 : Skel301D3Props sk modeId) (fu0 : Nat) :
    ((List.range sk.K).map fun t => (sk.sddEdgeNbrs.getD ((fu0 + t) % sk.K) #[]).size).sum =
      if sk.dddEdgeNbrs.size = 1 then 3 else 4 := by
  have hKPos : 0 < sk.K := by have := P3.hK; omega
  let e : Fin sk.K ≃ Fin sk.K := Equiv.ofBijective (fun t : Fin sk.K => ⟨(fu0 + t.val) % sk.K, Nat.mod_lt _ hKPos⟩)
    ⟨fun a b h => Fin.ext (by have := congrArg (fun x => (x + sk.K - fu0 % sk.K) % sk.K) (congrArg Fin.val h); simpa [add_mod_sub_cancel hKPos a.isLt, add_mod_sub_cancel hKPos b.isLt] using this),
     fun q => ⟨⟨(q.val + sk.K - fu0 % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩, Fin.ext (mod_add_sub_eq hKPos q.isLt)⟩⟩
  calc ((List.range sk.K).map fun t => (sk.sddEdgeNbrs.getD ((fu0 + t) % sk.K) #[]).size).sum
      = ∑ t : Fin sk.K, (sk.sddEdgeNbrs.getD ((fu0 + t.val) % sk.K) #[]).size := list_range_sum_eq_finset_sum _ _
    _ = ∑ i : Fin sk.K, (sk.sddEdgeNbrs.getD i.val #[]).size := Fintype.sum_equiv e _ _ fun _ => rfl
    _ = ((List.range sk.K).map fun i => (sk.sddEdgeNbrs.getD i #[]).size).sum := (list_range_sum_eq_finset_sum (fun i => (sk.sddEdgeNbrs.getD i #[]).size) sk.K).symm
    _ = _ := P3.hSddSum

theorem step_edge_sum_eq {K : Nat} (hKPos : 0 < K) (w : List Nat) (hWLen : w.length = K) :
    ((List.range K).map fun j => stepBndEdgeCount (w.getD j 0) (w.getD ((j + 1) % K) 0)).sum = w.sum := by
  have hB : ((List.range K).map fun j => befEdgeCount (w.getD j 0)).sum +
      ((List.range K).map fun j => aftEdgeCount (w.getD j 0)).sum = w.sum := by
    rw [list_range_sum_eq_finset_sum, list_range_sum_eq_finset_sum, ← Finset.sum_add_distrib]
    have hE : ∀ j : Fin K, befEdgeCount (w.getD j.val 0) + aftEdgeCount (w.getD j.val 0) = w.getD j.val 0 := by
      intro j; cases w.getD j.val 0 with | zero => rfl | succ x => cases x with | zero => rfl | succ n => simp [befEdgeCount, aftEdgeCount]
    calc (∑ j : Fin K, (befEdgeCount (w.getD j.val 0) + aftEdgeCount (w.getD j.val 0)))
        = ∑ j : Fin K, w.getD j.val 0 := Finset.sum_congr rfl fun j _ => hE j
      _ = ((List.range K).map fun j => w.getD j 0).sum := (list_range_sum_eq_finset_sum (fun j => w.getD j 0) K).symm
      _ = w.sum := congrArg List.sum (List.ext_getElem (by simp [hWLen]) fun i h1 _ => by
          simp [List.getD, show i < w.length by rw [hWLen]; simpa using h1])
  have hRot : ((List.range K).map fun j => aftEdgeCount (w.getD ((j + 1) % K) 0)).sum =
      ((List.range K).map fun j => aftEdgeCount (w.getD j 0)).sum := by
    rw [list_range_sum_eq_finset_sum, list_range_sum_eq_finset_sum]
    let e : Fin K ≃ Fin K := Equiv.ofBijective (fun j : Fin K => ⟨(j.val + 1) % K, Nat.mod_lt _ hKPos⟩)
      ⟨fun a b h => Fin.ext (succ_mod_cancel hKPos a.isLt b.isLt (congrArg Fin.val h)),
       fun q => ⟨⟨(q.val + K - 1) % K, Nat.mod_lt _ hKPos⟩, Fin.ext (prev_next_mod hKPos q.isLt)⟩⟩
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hSplit : ((List.range K).map fun j => stepBndEdgeCount (w.getD j 0) (w.getD ((j + 1) % K) 0)).sum =
      ((List.range K).map fun j => befEdgeCount (w.getD j 0)).sum +
      ((List.range K).map fun j => aftEdgeCount (w.getD ((j + 1) % K) 0)).sum := by
    rw [list_range_sum_eq_finset_sum, list_range_sum_eq_finset_sum, list_range_sum_eq_finset_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [hSplit, hRot, hB]

theorem dss_eq_zero_or_ear {sk : Skel301} {modeId : Nat} (P3 : Skel301D3Props sk modeId)
    {fu0 t : Nat} (_ht : t < sk.K) (pCur : Nat) (hpC : pCur = (fu0 + t) % sk.K) :
    let meta_ := mkSkelMeta301 sk modeId
    (meta_.earFm.contains pCur = true → ∃ e : Fin sk.ears.size, sk.ears[e].2 = pCur) ∧
    (meta_.earFu.contains pCur = true → ∃ e : Fin sk.ears.size, sk.i2f.getD sk.ears[e].1 0 = pCur) ∧
    (meta_.earFu.contains pCur = false → meta_.earFm.contains pCur = false →
      ∃ u : Fin sk.Kp, sk.i2f.getD u.val 0 = pCur ∧ meta_.dssAtFull.getD pCur none = some u.val) := by
  intro meta_
  have hKPos : 0 < sk.K := by have := P3.hK; omega
  have hpLt : pCur < sk.K := hpC ▸ Nat.mod_lt _ hKPos
  refine ⟨fun hm => ?_, fun hu => ?_, fun hnu hnm => ?_⟩
  · obtain ⟨p, hp, hEq⟩ := List.mem_map.mp ((ear_mem_iff pCur).2.1.mp hm)
    obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.mp hp
    exact ⟨⟨k, by simpa using hk⟩, by change (sk.ears[k]'(by simpa using hk)).2 = pCur; rw [show sk.ears[k]'(by simpa using hk) = p by simpa using hkp]; exact hEq⟩
  · obtain ⟨p, hp, hEq⟩ := List.mem_map.mp ((ear_mem_iff pCur).1.mp hu)
    obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.mp hp
    exact ⟨⟨k, by simpa using hk⟩, by change sk.i2f.getD (sk.ears[k]'(by simpa using hk)).1 0 = pCur; rw [show sk.ears[k]'(by simpa using hk) = p by simpa using hkp]; exact hEq⟩
  · have hNT : (sk.ears.toList.map (·.2)).contains pCur = false := Bool.eq_false_iff.mpr fun hc =>
      absurd ((ear_mem_iff pCur).2.1.mpr (List.contains_iff_mem.mp hc)) (by rw [hnm]; decide)
    obtain ⟨u, huLt, huE⟩ := P3.hI2fSurj pCur hpLt hNT
    exact ⟨⟨u, huLt⟩, huE, by rw [← huE]; exact (dssAtFull_spec P3).1 u huLt⟩


end

end DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
