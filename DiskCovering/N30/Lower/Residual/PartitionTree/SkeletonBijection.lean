module

public import DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
public import DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
public import DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
public import DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring
public import DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
public import DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter
public import DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
meta import DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring

/-!
Compact geometric alignment, `md[19]` / `md[78, 136]` `hNoOrd00`, `e1 = 1` profile
extraction, and remaining `k3Weighted` (`CyclicDP`) catalog-alignment module:

1. **Table-Free `Skel301{Clean,Cap,Excised}Match` Bijection Constructors**:
   `canonFaceType301`, `canonicalEdgeFlux301_int_eq`, `EdgeRoleSpec301`,
   `faceMatchesSymDesc_of_edges`, `FaceIso301`, `skel301CleanMatch_of_iso`,
   `skel301CapMatch_of_iso`, `skel301ExcisedMatch_of_iso`, `coreStepBnd_clean_bij`.
2. **Unconditional `md[19] zOnly` & `md[78, 136]` `hNoOrd00` Closure**:
   `capFn_add_quarter_le_22_10`, `tri_area_le_174_of_sqDist_le_four`,
   `no00_pair_excluded_of_deg4_clean_b16` (`8 A₀ - 32/5 ≈ 3.9923 > 3.92`),
   `md19_z_noOrd00_of_cover` (exact `CyclicDPAutoMode.cleanOrd.hNoOrd00`),
   and `excisedEar_noOrd00_pair_excluded`.
3. **Unconditional `md[78, 136]` `e1 = 1` Profile Extraction & `md[21,22,68,69,79]` Checks**:
   `d3_excisedEar_hShell_mem_enumD3`, `md78_f0_hFind_of_cover`, `md78_f1_hFind_of_cover`,
   `md136_hFind_of_cover`, exact `extra = 0` `native_decide` sub-catalog checks for
   `md[21, 22, 68, 69, 79]`, `cyclicDPFind_of_in_peel_catalog`, and `md20_md67_deg_caps_pure`.
-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonBijection

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Basic (vsub cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.RadialCapCore (sqDist)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation
  (edge_has_face full_rim_eq_outer full_edge_incidence face_count)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent unitBoundaryCells face_exists_third_label)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges directed_edge_unique directed_edge_owners
   positiveTriangle_valid positiveTriangle_vertices)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea (area)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling (edgeOfAdjacent touch_iff)
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence (positive_no_reverse)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
  (SimpleCycle exists_simpleCycle finRotate_val outgoing incoming)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget rho_pos)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 face_deficit_nonneg)
open DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch (cyclicDPAllPayloads)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (V301 Skel301 BndTable301 K301FullCert decodeK301FullCert mkSkelMeta301)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff adjacent_of_face interior_degree_ge_four
   interior_edge_second_face_of_mem three_cycle_is_face site_decomposition)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites BoundarySites siteDegree deepDegree shellNeighborDegree
   deepShellSites pureShellSites singlePocketCount doublePocketCount singleEarCount
   quadCapCount attachedLeafCount fanDegree oooBoundaryEdges shellBoundaryEdges
   disjoint_shell_deep disjoint_boundary_shell disjoint_boundary_deep
   shell_union_deep_eq_interior ShellSites_subset_interior DeepSites_subset_interior
   ShellSites_card DeepSites_card BoundarySites_card site_trichotomy
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique boundaryEdgeApex boundaryEdgeApex_spec boundaryEdgeFace_val
   boundaryEdgeApex_mem_boundary_or_shell boundaryPrev isRawOOOEars isSingleEar
   seven_le_boundary)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (ownerStep ownerPrev)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (ddsFaces dssFaces dddFaces)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization (deep_edge_face_double_count)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (deepRingEdges deepRingEdges_star_data deepRingEdges_balanced_nonempty
   deepRingEdges_cycle_covers_all DeepRingStarData deep_euler_of_connected)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (interiorNeighborCount)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (extractCentralPatchData shellRing dihedralShellRing dihedralShellIdx centralFaces
   centralFaces_card_eq centralPatch_size_eq_shellCount ssoFaces ssoFaces_card_eq
   ownerStep_val ownerStep_add)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (bridge_short_span_le bridge_insideSites_card_le_one no_oo_chord_of_clean
   directedBoundaryOf boundary_next_adjacent)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (capFn capFn_eq innerFaces innerAreaDeficit mem_innerFaces_of_deep
   face_area_le_capFn_mul_rho_sq unconditional_e0_innerAreaDeficit_le)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (deep_star_deg_cap_unconditional_of_cover pureShell_pocket_conservation_of_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring (no00_pair_excluded_of_deg4_inner)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec (E1StepTrace coreStepBnd coreStepBnd_partition)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalDihedralWord canonicalDihedralHShell)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (dpShift canonicalDihedralWord_getD canonicalDihedralHShell_getD checkHShellDihedralEq)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (canonicalEdgeFlux301 singleEar_oooBoundaryEdges_eq_of_cover findSkelIdxByHShellDihedral)
open DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring
  (SymFaceDesc FaceMatchesSymDesc BndMatchesSymDesc cleanCycleSymDescs earFu0 Skel301CleanMatch)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
  (capCycleSymDescs Skel301CapMatch E1MoveTrace excisedCycleSymDescs Skel301ExcisedMatch)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
  (buildSkel301CleanMatch_of_cover buildSkel301CapMatch_of_cover buildSkel301ExcisedMatch_of_cover)
open DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
  (canonHShell enumD3F0Clean enumD3F1Clean addOneEarHShell
   checkCyclicDPGroupCoversCanonList cyclicDPFind_of_canon_mem
   d3_cycle_step_profile sssFaces checkHShellDihedralEq_iff canonHShell_eq_of_dihedral)

open scoped BigOperators Classical

@[expose] public section

/-! ### Section 1: Explicit `Skel301{Clean,Cap,Excised}Match` Bijection Constructors -/

/-- Canonical `schema=301` face type code from vertex-class counts:
`DDD→1`, `SDD→3`, `DSS→2`, `SSS→6`, `SSO→5`, `SOO→4` (always `≠ 0`). -/
noncomputable def canonFaceType301 {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (f : D.Face) : Nat :=
  let nd := (f.val ∩ DeepSites D).card
  let ns := (f.val ∩ ShellSites D).card
  let nb := (f.val ∩ BoundarySites D).card
  if nd = 3 then 1 else if ns = 1 ∧ nd = 2 then 3 else if ns = 2 ∧ nd = 1 then 2
  else if ns = 3 then 6 else if ns = 2 ∧ nb = 1 then 5 else 4

theorem canonFaceType301_ne_zero {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (f : D.Face) : canonFaceType301 D f ≠ 0 := by
  unfold canonFaceType301; dsimp only; split_ifs <;> decide

private theorem edge_not_bnd_of_int {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {u v : Fin D.m}
    (hInt : u ∈ D.interiorSites ∨ v ∈ D.interiorSites) :
    (¬ ∃ k : Fin D.B, (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = (u, v)) ∧
    (¬ ∃ k : Fin D.B, (D.boundary.owner (D.boundary.next k), D.boundary.owner k) = (u, v)) :=
  ⟨fun ⟨k, hk⟩ => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      exact hInt.elim (fun h => (mem_interiorSites_iff D _).mp h (D.boundary.owner_boundary k))
        (fun h => (mem_interiorSites_iff D _).mp h (D.boundary.owner_boundary _)),
   fun ⟨k, hk⟩ => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      exact hInt.elim (fun h => (mem_interiorSites_iff D _).mp h (D.boundary.owner_boundary _))
        (fun h => (mem_interiorSites_iff D _).mp h (D.boundary.owner_boundary k))⟩

private theorem edge_not_cut_of_int {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {u v : Fin D.m}
    (cutOpt : Option (Fin D.B × Int × Int))
    (hInt : u ∈ D.interiorSites ∨ v ∈ D.interiorSites) :
    match cutOpt with
    | none => True
    | some (kEar, _, _) =>
      (u, v) ≠ (D.boundary.owner (ownerPrev D kEar),
                D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) ∧
      (u, v) ≠ (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)),
                D.boundary.owner (ownerPrev D kEar)) := by
  cases cutOpt with
  | none => trivial
  | some c =>
    rcases c with ⟨_, _, _⟩
    exact ⟨fun h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact hInt.elim (fun h1 => (mem_interiorSites_iff D _).mp h1 (D.boundary.owner_boundary _))
          (fun h2 => (mem_interiorSites_iff D _).mp h2 (D.boundary.owner_boundary _)),
      fun h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact hInt.elim (fun h1 => (mem_interiorSites_iff D _).mp h1 (D.boundary.owner_boundary _))
          (fun h2 => (mem_interiorSites_iff D _).mp h2 (D.boundary.owner_boundary _))⟩

/-- Zero-boilerplate interior evaluation of `canonicalEdgeFlux301` from the two incident faces. -/
theorem canonicalEdgeFlux301_int_eq {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (tb : BndTable301)
    (vRole : Fin D.m → V301) (faceType : D.Face → Nat)
    (odInt : Fin D.m × Fin D.m → Int) (wiBnd wjBnd : Fin D.B → Int)
    (cutOpt : Option (Fin D.B × Int × Int)) {u v : Fin D.m} {fS fO : D.Face}
    (hInt : u ∈ D.interiorSites ∨ v ∈ D.interiorSites)
    (hS : (u, v) ∈ directedEdges (positiveTriangle fS))
    (hO : (v, u) ∈ directedEdges (positiveTriangle fO)) :
    canonicalEdgeFlux301 D tb vRole faceType odInt wiBnd wjBnd cutOpt (u, v) =
      tb.eLxLe (faceType fS) (faceType fO) (vRole u) (vRole v) (odInt (u, v)) false 0 0 := by
  obtain ⟨hNF, hNR⟩ := edge_not_bnd_of_int D hInt
  have hIntEx : (∃ f : D.Face, (u, v) ∈ directedEdges (positiveTriangle f)) ∧
      (∃ f : D.Face, ((u, v) : Fin D.m × Fin D.m).swap ∈ directedEdges (positiveTriangle f)) :=
    ⟨⟨fS, hS⟩, ⟨fO, hO⟩⟩
  unfold canonicalEdgeFlux301
  cases cutOpt with
  | none =>
    dsimp only
    rw [dite_eq_right (fun h => absurd h hNF), dite_eq_right (fun h => absurd h hNR), dite_eq_left hIntEx]
    rw [directed_edge_unique D.normalizedCover _ _ (u, v) (Classical.choose_spec hIntEx.1) hS,
        directed_edge_unique D.normalizedCover _ _ (v, u) (Classical.choose_spec hIntEx.2) hO]
  | some c =>
    rcases c with ⟨kEar, wiC, wjC⟩
    have hnc := edge_not_cut_of_int D (some (kEar, wiC, wjC)) hInt
    simp only [hnc.1, hnc.2, ↓reduceIte]
    rw [dite_eq_right (fun h => absurd h hNF), dite_eq_right (fun h => absurd h hNR), dite_eq_left hIntEx]
    rw [directed_edge_unique D.normalizedCover _ _ (u, v) (Classical.choose_spec hIntEx.1) hS,
        directed_edge_unique D.normalizedCover _ _ (v, u) (Classical.choose_spec hIntEx.2) hO]

/-- Pure combinatorial edge specification for one directed edge `(u, v)` of a face `f`. -/
inductive EdgeRoleSpec301 {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (vRole : Fin D.m → V301) (faceType : D.Face → Nat)
    (odInt : Fin D.m × Fin D.m → Int) (wiBnd wjBnd : Fin D.B → Int)
    (cutOpt : Option (Fin D.B × Int × Int))
    (u v : Fin D.m) (ftS ftO : Nat) (eu ev : V301) (od : Int)
    (isCut : Bool) (wi wj : Int) : Prop where
  | interior (fS fO : D.Face) (hInt : u ∈ D.interiorSites ∨ v ∈ D.interiorSites)
      (hS : (u, v) ∈ directedEdges (positiveTriangle fS))
      (hO : (v, u) ∈ directedEdges (positiveTriangle fO))
      (hFtS : faceType fS = ftS) (hFtO : faceType fO = ftO)
      (hEu : vRole u = eu) (hEv : vRole v = ev)
      (hOd : odInt (u, v) = od) (hCut : isCut = false) (hWi : wi = 0) (hWj : wj = 0)
  | bndFwd (k : Fin D.B)
      (hEq : (u, v) = (D.boundary.owner k, D.boundary.owner (D.boundary.next k)))
      (hFtS : ftS = 4) (hFtO : ftO = 0) (hEu : vRole u = eu) (hEv : vRole v = ev)
      (hOd : od = 0) (hCut : isCut = false) (hWi : wi = wiBnd k) (hWj : wj = wjBnd k)
  | cutFwd (kEar : Fin D.B) (wiC wjC : Int)
      (hCutOpt : cutOpt = some (kEar, wiC, wjC))
      (hEq : (u, v) = (D.boundary.owner (ownerPrev D kEar),
                       D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))))
      (hFtS : ftS = 4) (hFtO : ftO = 0) (hEu : vRole u = eu) (hEv : vRole v = ev)
      (hOd : od = 0) (hCut : isCut = true) (hWi : wi = wiC) (hWj : wj = wjC)

private theorem ownerStep_two_ne_next {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    D.boundary.next k ≠ ownerStep D 2 k ∧ D.boundary.next (ownerStep D 2 k) ≠ k := by
  have h7 := seven_le_boundary D
  have hl := k.isLt
  have hS : (ownerStep D 2 k).val = (k.val + 2) % D.B := ownerStep_val D 2 k
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hv := congrArg Fin.val h
    have hN : (D.boundary.next k).val = (k.val + 1) % D.B := rfl
    rw [hN, hS] at hv
    by_cases c1 : k.val + 1 < D.B
    · rw [Nat.mod_eq_of_lt c1] at hv
      by_cases c2 : k.val + 2 < D.B
      · rw [Nat.mod_eq_of_lt c2] at hv; omega
      · rw [show k.val + 2 = D.B by omega, Nat.mod_self] at hv; omega
    · rw [show k.val + 1 = D.B by omega, Nat.mod_self,
          show k.val + 2 = 1 + D.B by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have hv := congrArg Fin.val h
    have hN : (D.boundary.next (ownerStep D 2 k)).val = ((ownerStep D 2 k).val + 1) % D.B := rfl
    rw [hN, hS, Nat.mod_add_mod, Nat.add_assoc] at hv
    by_cases c1 : k.val + 3 < D.B
    · rw [Nat.mod_eq_of_lt c1] at hv; omega
    · rw [show k.val + 3 = (k.val + 3 - D.B) + D.B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega

private theorem edgeRoleSpec301_flux_eq {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (tb : BndTable301)
    (vRole : Fin D.m → V301) (faceType : D.Face → Nat)
    (odInt : Fin D.m × Fin D.m → Int) (wiBnd wjBnd : Fin D.B → Int)
    (cutOpt : Option (Fin D.B × Int × Int)) {u v : Fin D.m} {ftS ftO : Nat}
    {eu ev : V301} {od : Int} {isCut : Bool} {wi wj : Int}
    (hSpec : EdgeRoleSpec301 D vRole faceType odInt wiBnd wjBnd cutOpt
      u v ftS ftO eu ev od isCut wi wj) :
    canonicalEdgeFlux301 D tb vRole faceType odInt wiBnd wjBnd cutOpt (u, v) =
      tb.eLxLe ftS ftO eu ev od isCut wi wj := by
  cases hSpec with
  | interior fS fO hInt hS hO hFtS hFtO hEu hEv hOd hCut hWi hWj =>
    rw [canonicalEdgeFlux301_int_eq D tb vRole faceType odInt wiBnd wjBnd cutOpt hInt hS hO,
        hFtS, hFtO, hEu, hEv, hOd, hCut, hWi, hWj]
  | bndFwd k hEq hFtS hFtO hEu hEv hOd hCut hWi hWj =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have hCutNone :
        (match cutOpt with
          | none => (none : Option (Int × Int))
          | some (kEar, wiC, wjC) =>
            let ui := D.boundary.owner (ownerPrev D kEar)
            let uj := D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))
            if (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = (ui, uj) then
              some (tb.eLxLe 4 0 (vRole ui) (vRole uj) 0 true wiC wjC)
            else if (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = (uj, ui) then
              let p := tb.eLxLe 4 0 (vRole ui) (vRole uj) 0 true wiC wjC
              some (-p.1, -p.2)
            else none) = none := by
      cases cutOpt with
      | none => rfl
      | some c =>
        rcases c with ⟨kEar, _, _⟩
        have hne := ownerStep_two_ne_next D (ownerPrev D kEar)
        have h1 : (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ≠
            (D.boundary.owner (ownerPrev D kEar),
             D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) := fun h => by
          have hk1 := D.owner_injective (Prod.mk.inj h).1
          have hk2 := D.owner_injective (Prod.mk.inj h).2
          rw [hk1] at hk2; exact hne.1 hk2
        have h2 : (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ≠
            (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)),
             D.boundary.owner (ownerPrev D kEar)) := fun h => by
          have hk1 := D.owner_injective (Prod.mk.inj h).1
          have hk2 := D.owner_injective (Prod.mk.inj h).2
          rw [hk1] at hk2; exact hne.2 hk2
        simp only [h1, h2, ↓reduceIte]
    have hEx : ∃ j : Fin D.B, (D.boundary.owner j, D.boundary.owner (D.boundary.next j)) =
        (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) := ⟨k, rfl⟩
    unfold canonicalEdgeFlux301
    cases cutOpt with
    | none =>
      dsimp only
      rw [dite_eq_left hEx]
      rw [D.owner_injective (Prod.mk.inj (Classical.choose_spec hEx)).1,
          hFtS, hFtO, hEu, hEv, hOd, hCut, hWi, hWj]
    | some c =>
      rcases c with ⟨kEar, _, _⟩
      have hne := ownerStep_two_ne_next D (ownerPrev D kEar)
      have h1 : (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ≠
          (D.boundary.owner (ownerPrev D kEar),
           D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) := fun h => by
        have hk1 := D.owner_injective (Prod.mk.inj h).1
        have hk2 := D.owner_injective (Prod.mk.inj h).2
        rw [hk1] at hk2; exact hne.1 hk2
      have h2 : (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ≠
          (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)),
           D.boundary.owner (ownerPrev D kEar)) := fun h => by
        have hk1 := D.owner_injective (Prod.mk.inj h).1
        have hk2 := D.owner_injective (Prod.mk.inj h).2
        rw [hk1] at hk2; exact hne.2 hk2
      simp only [h1, h2, ↓reduceIte]
      rw [dite_eq_left hEx]
      rw [D.owner_injective (Prod.mk.inj (Classical.choose_spec hEx)).1,
          hFtS, hFtO, hEu, hEv, hOd, hCut, hWi, hWj]
  | cutFwd kEar wiC wjC hCutOpt hEq hFtS hFtO hEu hEv hOd hCut hWi hWj =>
    subst hCutOpt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    unfold canonicalEdgeFlux301
    simp only [↓reduceIte, hFtS, hFtO, hEu, hEv, hOd, hCut, hWi, hWj]

/-- Zero-`BndTable301` constructor for `FaceMatchesSymDesc` from `EdgeRoleSpec301` triples. -/
theorem faceMatchesSymDesc_of_edges {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    (vRole : Fin D.m → V301) (faceType : D.Face → Nat)
    (odInt : Fin D.m × Fin D.m → Int) (wiBnd wjBnd : Fin D.B → Int)
    (cutOpt : Option (Fin D.B × Int × Int)) (f : D.Face) (d : SymFaceDesc) (v0 v1 v2 : Fin D.m)
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
    (hv0 : v0 ∈ f.val) (hv1 : v1 ∈ f.val) (hv2 : v2 ∈ f.val)
    (hD0 : (v1, v2) ∈ directedEdges (positiveTriangle f))
    (hD1 : (v2, v0) ∈ directedEdges (positiveTriangle f))
    (hD2 : (v0, v1) ∈ directedEdges (positiveTriangle f))
    (hr0 : vRole v0 = d.v0) (hr1 : vRole v1 = d.v1) (hr2 : vRole v2 = d.v2)
    (hE0 : EdgeRoleSpec301 D vRole faceType odInt wiBnd wjBnd cutOpt
      v1 v2 d.ft0S d.ft0O d.e0u d.e0v d.od0 d.isCut0 d.w0i d.w0j)
    (hE1 : EdgeRoleSpec301 D vRole faceType odInt wiBnd wjBnd cutOpt
      v2 v0 d.ft1S d.ft1O d.e1u d.e1v d.od1 false 0 0)
    (hE2 : EdgeRoleSpec301 D vRole faceType odInt wiBnd wjBnd cutOpt
      v0 v1 d.ft2S d.ft2O d.e2u d.e2v d.od2 false 0 0) :
    FaceMatchesSymDesc D vRole faceType odInt wiBnd wjBnd cutOpt f d :=
  ⟨v0, v1, v2, h01, h12, h02, hv0, hv1, hv2, hr0, hr1, hr2, fun tb => by
    simp only [hD0, hD1, hD2, ↓reduceIte]
    exact ⟨edgeRoleSpec301_flux_eq D tb _ _ _ _ _ _ hE0,
           edgeRoleSpec301_flux_eq D tb _ _ _ _ _ _ hE1,
           edgeRoleSpec301_flux_eq D tb _ _ _ _ _ _ hE2⟩⟩

/-- Pure combinatorial face-to-`SymFaceDesc` triple isomorphism (zero `BndTable301`). -/
def FaceIso301 {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (vRole : Fin D.m → V301) (odInt : Fin D.m × Fin D.m → Int)
    (wiBnd wjBnd : Fin D.B → Int) (cutOpt : Option (Fin D.B × Int × Int))
    (f : D.Face) (d : SymFaceDesc) : Prop :=
  ∃ (v0 v1 v2 : Fin D.m),
    v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
    (v1, v2) ∈ directedEdges (positiveTriangle f) ∧
    (v2, v0) ∈ directedEdges (positiveTriangle f) ∧
    (v0, v1) ∈ directedEdges (positiveTriangle f) ∧
    vRole v0 = d.v0 ∧ vRole v1 = d.v1 ∧ vRole v2 = d.v2 ∧
    EdgeRoleSpec301 D vRole (canonFaceType301 D) odInt wiBnd wjBnd cutOpt
      v1 v2 d.ft0S d.ft0O d.e0u d.e0v d.od0 d.isCut0 d.w0i d.w0j ∧
    EdgeRoleSpec301 D vRole (canonFaceType301 D) odInt wiBnd wjBnd cutOpt
      v2 v0 d.ft1S d.ft1O d.e1u d.e1v d.od1 false 0 0 ∧
    EdgeRoleSpec301 D vRole (canonFaceType301 D) odInt wiBnd wjBnd cutOpt
      v0 v1 d.ft2S d.ft2O d.e2u d.e2v d.od2 false 0 0

theorem faceMatches_of_faceIso301 {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (vRole : Fin D.m → V301)
    (odInt : Fin D.m × Fin D.m → Int) (wiBnd wjBnd : Fin D.B → Int)
    (cutOpt : Option (Fin D.B × Int × Int)) {f : D.Face} {d : SymFaceDesc}
    (h : FaceIso301 D vRole odInt wiBnd wjBnd cutOpt f d) :
    FaceMatchesSymDesc D vRole (canonFaceType301 D) odInt wiBnd wjBnd cutOpt f d := by
  rcases h with ⟨v0, v1, v2, h01, h12, h02, hv0, hv1, hv2, hD0, hD1, hD2, hr0, hr1, hr2, e0, e1, e2⟩
  exact faceMatchesSymDesc_of_edges D vRole (canonFaceType301 D) odInt wiBnd wjBnd cutOpt f d
    v0 v1 v2 h01 h12 h02 hv0 hv1 hv2 hD0 hD1 hD2 hr0 hr1 hr2 e0 e1 e2

/-- Pure combinatorial clean skeleton isomorphism (no `faceType`, no `BndTable301`). -/
structure CleanSkel301Iso (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId : Nat) (hK : shellCount D = sk.K) (skShift : Nat) (mirror : Bool) : Type where
  vRole : Fin D.m → V301
  odInt : Fin D.m × Fin D.m → Int
  hOdAnti : ∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e
  deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D}
  hDeepRole : ∀ dj : Fin sk.d,
    vRole (deepBij dj).val = (mkSkelMeta301 sk modeId).dv.getD dj.val default
  hShellRole : ∀ t : Fin sk.K,
    vRole (dihedralShellRing D (hK ▸ shellCount_pos_of_residual D hT)
      (fun s : Fin sk.K => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
        (s.cast hK.symm))
      (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror t) =
    (mkSkelMeta301 sk modeId).sv ((earFu0 sk modeId + t.val) % sk.K)
      ((canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror).getD t.val 0)
  faceBij : D.Face ≃ Fin (cleanCycleSymDescs sk modeId 0
    (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror)).1.length
  bndBij : Fin D.B ≃ Fin (cleanCycleSymDescs sk modeId 0
    (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror)).2.length
  hFaceIso : ∀ f : D.Face,
    FaceIso301 D vRole odInt (fun _ => 0) (fun _ => 0) none f
      ((cleanCycleSymDescs sk modeId 0
        (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror)).1[(faceBij f).val]'(faceBij f).isLt)
  hBndIso : ∀ k : Fin D.B,
    let d := (cleanCycleSymDescs sk modeId 0
      (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror)).2[(bndBij k).val]'(bndBij k).isLt
    d.oa = (if mirror then vRole (D.boundary.owner (D.boundary.next k)) else vRole (D.boundary.owner k)) ∧
    d.ob = (if mirror then vRole (D.boundary.owner k) else vRole (D.boundary.owner (D.boundary.next k))) ∧
    d.isCut = false ∧ d.wi = 0 ∧ d.wj = 0 ∧
    (mirror = true → vRole (D.boundary.owner k) = vRole (D.boundary.owner (D.boundary.next k)))

/-- Explicit `Skel301CleanMatch` bijection constructor directly from `CleanSkel301Iso`. -/
noncomputable def skel301CleanMatch_of_iso {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D}
    {ha0 : attachedLeafCount D = 0} {sk : Skel301} {modeId : Nat}
    {hK : shellCount D = sk.K} {skShift : Nat} {mirror : Bool}
    (iso : CleanSkel301Iso D hT ha0 sk modeId hK skShift mirror) :
    Skel301CleanMatch D hT ha0 sk modeId 0 hK skShift mirror :=
  buildSkel301CleanMatch_of_cover D hT ha0 sk modeId hK skShift mirror
    iso.vRole (canonFaceType301 D) (canonFaceType301_ne_zero D) iso.odInt iso.hOdAnti
    iso.deepBij iso.hDeepRole iso.hShellRole iso.faceBij iso.bndBij
    (fun f => faceMatches_of_faceIso301 D _ _ _ _ _ (iso.hFaceIso f)) iso.hBndIso

/-- Pure combinatorial single-cap (`c2 = 1`) skeleton isomorphism. -/
structure CapSkel301Iso (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId : Nat) (hKFull : shellCount D = sk.K + 2)
    (shift : Nat) (mirror : Bool) (capIdx diag : Nat) : Type where
  vRole : Fin D.m → V301
  odInt : Fin D.m × Fin D.m → Int
  hOdAnti : ∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e
  deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D}
  hDeepRole : ∀ dj : Fin sk.d,
    vRole (deepBij dj).val = (mkSkelMeta301 sk modeId).dv.getD dj.val default
  hCoreShellRole : ∀ t : Fin sk.K,
    let i := if t.val ≤ capIdx then t.val else t.val + 2
    vRole (dihedralShellRing D (hKFull ▸ shellCount_pos_of_residual D hT)
      (fun s : Fin (sk.K + 2) => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
        (s.cast hKFull.symm))
      shift mirror ⟨i, by dsimp only [i]; split_ifs <;> omega⟩) =
    (mkSkelMeta301 sk modeId).sv t.val ((canonicalDihedralWord D hT ha0 hKFull shift mirror).getD i 0)
  hTipARole : ∀ (hCapLt : capIdx < sk.K),
    vRole (dihedralShellRing D (hKFull ▸ shellCount_pos_of_residual D hT)
      (fun s : Fin (sk.K + 2) => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
        (s.cast hKFull.symm))
      shift mirror ⟨capIdx + 1, by omega⟩) =
    (mkSkelMeta301 sk modeId).svCap 1 ((canonicalDihedralWord D hT ha0 hKFull shift mirror).getD (capIdx + 1) 0) diag
  hTipBRole : ∀ (hCapLt : capIdx < sk.K),
    vRole (dihedralShellRing D (hKFull ▸ shellCount_pos_of_residual D hT)
      (fun s : Fin (sk.K + 2) => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
        (s.cast hKFull.symm))
      shift mirror ⟨capIdx + 2, by omega⟩) =
    (mkSkelMeta301 sk modeId).svCap 2 ((canonicalDihedralWord D hT ha0 hKFull shift mirror).getD (capIdx + 2) 0) diag
  faceBij : D.Face ≃ Fin (capCycleSymDescs sk modeId
    (canonicalDihedralWord D hT ha0 hKFull shift mirror) capIdx diag).1.length
  bndBij : Fin D.B ≃ Fin (capCycleSymDescs sk modeId
    (canonicalDihedralWord D hT ha0 hKFull shift mirror) capIdx diag).2.length
  hFaceIso : ∀ f : D.Face,
    FaceIso301 D vRole odInt (fun _ => 0) (fun _ => 0) none f
      ((capCycleSymDescs sk modeId
        (canonicalDihedralWord D hT ha0 hKFull shift mirror) capIdx diag).1[(faceBij f).val]'(faceBij f).isLt)
  hBndIso : ∀ k : Fin D.B,
    let d := (capCycleSymDescs sk modeId
      (canonicalDihedralWord D hT ha0 hKFull shift mirror) capIdx diag).2[(bndBij k).val]'(bndBij k).isLt
    d.oa = (if mirror then vRole (D.boundary.owner (D.boundary.next k)) else vRole (D.boundary.owner k)) ∧
    d.ob = (if mirror then vRole (D.boundary.owner k) else vRole (D.boundary.owner (D.boundary.next k))) ∧
    d.isCut = false ∧ d.wi = 0 ∧ d.wj = 0 ∧
    (mirror = true → vRole (D.boundary.owner k) = vRole (D.boundary.owner (D.boundary.next k)))

/-- Explicit `Skel301CapMatch` bijection constructor directly from `CapSkel301Iso`. -/
noncomputable def skel301CapMatch_of_iso {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D}
    {ha0 : attachedLeafCount D = 0} {sk : Skel301} {modeId : Nat}
    {hKFull : shellCount D = sk.K + 2} {shift : Nat} {mirror : Bool} {capIdx diag : Nat}
    (iso : CapSkel301Iso D hT ha0 sk modeId hKFull shift mirror capIdx diag) :
    Skel301CapMatch D hT ha0 sk modeId hKFull shift mirror capIdx diag :=
  buildSkel301CapMatch_of_cover D hT ha0 sk modeId hKFull shift mirror capIdx diag
    iso.vRole (canonFaceType301 D) (canonFaceType301_ne_zero D) iso.odInt iso.hOdAnti
    iso.deepBij iso.hDeepRole iso.hCoreShellRole iso.hTipARole iso.hTipBRole
    iso.faceBij iso.bndBij
    (fun f => faceMatches_of_faceIso301 D _ _ _ _ _ (iso.hFaceIso f)) iso.hBndIso

/-- Pure combinatorial excised-ear (`e1 = 1`) skeleton isomorphism. -/
structure ExcisedSkel301Iso (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId psiMode e1Flag : Nat)
    (hK : shellCount D = sk.K) (skShift : Nat) (mirror : Bool)
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (word : List Nat) (e1Tr : E1StepTrace)
    (tr : E1MoveTrace sk.K e1Flag psiMode word e1Tr) : Type where
  vRole : Fin D.m → V301
  odInt : Fin D.m × Fin D.m → Int
  hOdAnti : ∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e
  wiBnd : Fin D.B → Int
  wjBnd : Fin D.B → Int
  wiCut : Int
  wjCut : Int
  hPsiCancel :
    psiMode = 0 ∨
    (wjBnd (ownerPrev D (ownerPrev D kEar)) + wiCut = 0 ∧
     wiBnd (D.boundary.next kEar) + wjCut = 0 ∧
     ∀ k : Fin D.B, k ≠ kEar → k ≠ ownerPrev D kEar → k ≠ D.boundary.next kEar →
       wiBnd k + wjBnd (ownerPrev D k) = 0)
  deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D}
  hDeepRole : ∀ dj : Fin sk.d,
    vRole (deepBij dj).val = (mkSkelMeta301 sk modeId).dv.getD dj.val default
  hShellRole : ∀ t : Fin sk.K,
    vRole (dihedralShellRing D (hK ▸ shellCount_pos_of_residual D hT)
      (fun s : Fin sk.K => shellRing (extractCentralPatchData D hT (canonicalCoreCover D hT ha0))
        (s.cast hK.symm))
      (dpShift sk.K (earFu0 sk modeId) skShift mirror) mirror t) =
    (mkSkelMeta301 sk modeId).sv ((earFu0 sk modeId + t.val) % sk.K) (word.getD t.val 0)
  faceBij :
    {f : D.Face // f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)} ≃
      Fin (excisedCycleSymDescs sk modeId psiMode word tr).1.length
  bndBij :
    Option {k : Fin D.B // k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)} ≃
      Fin (excisedCycleSymDescs sk modeId psiMode word tr).2.length
  hFaceIso :
    ∀ f : {f : D.Face // f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)},
      FaceIso301 D vRole odInt wiBnd wjBnd (some (kEar, wiCut, wjCut)) f.val
        ((excisedCycleSymDescs sk modeId psiMode word tr).1[(faceBij f).val]'(faceBij f).isLt)
  hBndIso :
    ∀ k : {k : Fin D.B // k ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)},
      BndMatchesSymDesc D mirror vRole wiBnd wjBnd k.val
        ((excisedCycleSymDescs sk modeId psiMode word tr).2[(bndBij (some k)).val]'(bndBij (some k)).isLt)
  hCutIso :
    let d := (excisedCycleSymDescs sk modeId psiMode word tr).2[(bndBij none).val]'(bndBij none).isLt
    d.oa = (if mirror then vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))
            else vRole (D.boundary.owner (ownerPrev D kEar))) ∧
    d.ob = (if mirror then vRole (D.boundary.owner (ownerPrev D kEar))
            else vRole (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))) ∧
    d.isCut = true ∧ d.wi = (if mirror then wjCut else wiCut) ∧ d.wj = (if mirror then wiCut else wjCut)

/-- Explicit `Skel301ExcisedMatch` bijection constructor directly from `ExcisedSkel301Iso`. -/
noncomputable def skel301ExcisedMatch_of_iso {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D}
    {ha0 : attachedLeafCount D = 0} {sk : Skel301} {modeId psiMode e1Flag : Nat}
    {hK : shellCount D = sk.K} {skShift : Nat} {mirror : Bool}
    {kEar : Fin D.B} {hEar : isRawOOOEars D kEar}
    {word : List Nat} {e1Tr : E1StepTrace}
    {tr : E1MoveTrace sk.K e1Flag psiMode word e1Tr}
    (iso : ExcisedSkel301Iso D hT ha0 sk modeId psiMode e1Flag hK skShift mirror
      kEar hEar word e1Tr tr) :
    Skel301ExcisedMatch D hT ha0 sk modeId psiMode e1Flag hK skShift mirror
      kEar hEar word e1Tr tr :=
  buildSkel301ExcisedMatch_of_cover D hT ha0 sk modeId psiMode e1Flag hK skShift mirror
    kEar hEar word e1Tr tr iso.vRole (canonFaceType301 D) (canonFaceType301_ne_zero D)
    iso.odInt iso.hOdAnti iso.wiBnd iso.wjBnd iso.wiCut iso.wjCut iso.hPsiCancel
    iso.deepBij iso.hDeepRole iso.hShellRole iso.faceBij iso.bndBij
    (fun f => faceMatches_of_faceIso301 D _ _ _ _ _ (iso.hFaceIso f))
    iso.hBndIso iso.hCutIso

/-- Unconditional clean boundary-edge bijection `Fin D.B ≃ Σ t: Fin K, coreStepBnd t`. -/
noncomputable def coreStepBnd_clean_bij (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅) {K : Nat} (hK : shellCount D = K)
    (shift : Nat) (mirror : Bool) :
    Fin D.B ≃ Σ t : Fin K,
      {k : Fin D.B // k ∈ coreStepBnd D hT (canonicalCoreCover D hT ha0) hK
        (hK ▸ shellCount_pos_of_residual D hT) shift mirror t} :=
  let hKPos := hK ▸ shellCount_pos_of_residual D hT
  let part := coreStepBnd_partition D hT (canonicalCoreCover D hT ha0) hClean hK hKPos shift mirror
  Equiv.symm (Equiv.ofBijective (fun p => p.2.val)
    ⟨fun a b hab => by
      by_cases ht : a.1 = b.1
      · rcases a with ⟨ta, ka⟩; rcases b with ⟨tb, kb⟩; dsimp only at ht hab; subst ht
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hab))
      · have hb' : a.2.val ∈ coreStepBnd D hT (canonicalCoreCover D hT ha0) hK hKPos shift mirror b.1 := by
          rw [show a.2.val = b.2.val from hab]; exact b.2.property
        exact (Finset.disjoint_left.mp (part.2.2 a.1 b.1 ht) a.2.property hb').elim,
     fun k => by
      have hk : k ∈ Finset.univ.biUnion
          (coreStepBnd D hT (canonicalCoreCover D hT ha0) hK hKPos shift mirror) := by
        have := part.1; rw [Finset.empty_union] at this; rw [← this]; exact Finset.mem_univ k
      obtain ⟨t, _, hkt⟩ := Finset.mem_biUnion.mp hk
      exact ⟨⟨t, ⟨k, hkt⟩⟩, rfl⟩⟩)

/-! ### Section 2: Unconditional `md[19] zOnly` & `md[78, 136]` `hNoOrd00` Closure -/

/-- Exact pure-algebra bound `capFn u + u / 4 ≤ 22 / 10` for all `u ∈ [0, 4]`
(`(24/5 + c²)² - (4 - c²)(2 + c)² = 2(c² + c - 1)² + (38/5)(c - 15/19)² + 144/475 > 0`). -/
theorem capFn_add_quarter_le_22_10 {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    capFn u + u / 4 ≤ 22 / 10 := by
  rw [capFn_eq]
  set l := Real.sqrt u; set c := Real.sqrt (4 - u)
  have hl0 : 0 ≤ l := Real.sqrt_nonneg u; have hc0 : 0 ≤ c := Real.sqrt_nonneg (4 - u)
  have hl2 : l ^ 2 = u := Real.sq_sqrt hu0; have hc2 : c ^ 2 = 4 - u := Real.sq_sqrt (by linarith)
  rw [show 4 * u - u ^ 2 = u * (4 - u) by ring, Real.sqrt_mul hu0]
  have hsq : (l * (2 + c)) ^ 2 ≤ (24 / 5 + c ^ 2) ^ 2 := by
    rw [mul_pow, hl2, show u = 4 - c ^ 2 by linarith]
    nlinarith [sq_nonneg (c ^ 2 + c - 1), sq_nonneg (c - 15 / 19)]
  have hlin : l * (2 + c) ≤ 24 / 5 + c ^ 2 := by
    nlinarith [mul_nonneg hl0 (show 0 ≤ 2 + c by linarith), sq_nonneg c]
  linarith

/-- Any triangle with pairwise `sqDist ≤ 4 * ρ²` has area `≤ (174/100) * ρ²`. -/
theorem tri_area_le_174_of_sqDist_le_four (p q r : ℝ × ℝ) {ρ : ℝ} (_hρ : 0 ≤ ρ)
    (h1 : sqDist p q ≤ 4 * ρ ^ 2) (h2 : sqDist q r ≤ 4 * ρ ^ 2) (h3 : sqDist r p ≤ 4 * ρ ^ 2) :
    |cross (vsub q p) (vsub r p)| / 2 ≤ (174 / 100 : ℝ) * ρ ^ 2 := by
  set a := sqDist p q; set b := sqDist q r; set c := sqDist r p
  have ha0 : 0 ≤ a := by dsimp [a, sqDist]; positivity
  have hb0 : 0 ≤ b := by dsimp [b, sqDist]; positivity
  have hc0 : 0 ≤ c := by dsimp [c, sqDist]; positivity
  have hHeron : 4 * (cross (vsub q p) (vsub r p)) ^ 2 =
      2 * (a * b + b * c + c * a) - (a ^ 2 + b ^ 2 + c ^ 2) := by
    dsimp [a, b, c, sqDist, cross, vsub]; ring
  have hSumSq : 2 * (a * b + b * c + c * a) - (a ^ 2 + b ^ 2 + c ^ 2) ≤ (a + b + c) ^ 2 / 3 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hS : a + b + c ≤ 12 * ρ ^ 2 := by linarith
  have hAbsSq : |cross (vsub q p) (vsub r p)| ^ 2 ≤ ((348 / 100 : ℝ) * ρ ^ 2) ^ 2 := by
    rw [sq_abs]
    have : (a + b + c) ^ 2 ≤ (12 * ρ ^ 2) ^ 2 := by nlinarith [sq_nonneg ρ]
    nlinarith [sq_nonneg (ρ ^ 2)]
  have hAbsLe : |cross (vsub q p) (vsub r p)| ≤ (348 / 100 : ℝ) * ρ ^ 2 := by
    nlinarith [abs_nonneg (cross (vsub q p) (vsub r p)), sq_nonneg ρ]
  linarith

private theorem sqDist_symm_pt (p q : ℝ × ℝ) : sqDist p q = sqDist q p := by
  dsimp [sqDist]; ring

private theorem face_sqDist_le_four {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (f : D.Face) {a b : Fin D.m}
    (ha : a ∈ f.val) (hb : b ∈ f.val) : sqDist (D.center a) (D.center b) ≤ 4 * D.rho ^ 2 := by
  have h1 := D.witness_rods f ha; have h2 := D.witness_rods f hb
  set w := D.witness f
  change (w.1 - (D.center a).1) ^ 2 + (w.2 - (D.center a).2) ^ 2 ≤ D.rho ^ 2 at h1
  change (w.1 - (D.center b).1) ^ 2 + (w.2 - (D.center b).2) ^ 2 ≤ D.rho ^ 2 at h2
  change ((D.center a).1 - (D.center b).1) ^ 2 + ((D.center a).2 - (D.center b).2) ^ 2 ≤ 4 * D.rho ^ 2
  rw [show (D.center a).1 - (D.center b).1 = (w.1 - (D.center b).1) - (w.1 - (D.center a).1) by ring,
      show (D.center a).2 - (D.center b).2 = (w.2 - (D.center b).2) - (w.2 - (D.center a).2) by ring]
  nlinarith [sq_nonneg ((w.1 - (D.center b).1) + (w.1 - (D.center a).1)),
             sq_nonneg ((w.2 - (D.center b).2) + (w.2 - (D.center a).2))]

private theorem face_area_dir_triple {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (f : D.Face) {a b c : Fin D.m}
    (hdir : directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)}) :
    area f = (cross (D.center a) (D.center b) + cross (D.center b) (D.center c) +
      cross (D.center c) (D.center a)) / 2 := by
  have ht := positiveTriangle_valid D.normalizedCover f
  set T := positiveTriangle f
  have hab : (a, b) ∈ directedEdges T := by rw [hdir]; simp
  have hbc : (b, c) ∈ directedEdges T := by rw [hdir]; simp
  have hmem : (a = T.a ∧ b = T.b ∧ c = T.c) ∨
      (a = T.b ∧ b = T.c ∧ c = T.a) ∨ (a = T.c ∧ b = T.a ∧ c = T.b) := by
    simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab hbc
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hbc with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
      · exact (ht.1.1 h.symm).elim
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact (ht.2.1.1 h).elim
    · rcases hbc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
      · exact (ht.2.2.1 h).elim
      · exact (ht.2.1.1 h.symm).elim
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · rcases hbc with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact (ht.1.1 h).elim
      · exact (ht.2.2.1 h.symm).elim
  have h1 : (T.a, T.b) ≠ (T.b, T.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have h2 : (T.a, T.b) ≠ (T.c, T.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have h3 : (T.b, T.c) ≠ (T.c, T.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  change (∑ e ∈ directedEdges T, cross (D.center e.1) (D.center e.2)) / 2 = _
  rw [show directedEdges T = {(T.a, T.b), (T.b, T.c), (T.c, T.a)} from rfl,
      Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]), Finset.sum_singleton]
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring

private theorem shoelace_quad_quarter (p q r s : ℝ × ℝ) :
    (cross p q + cross q r + cross r s + cross s p) / 2 ≤
      (sqDist p q + sqDist q r + sqDist r s + sqDist s p) / 4 := by
  have hid : cross p q + cross q r + cross r s + cross s p =
      cross (vsub q p) (vsub r q) + cross (vsub s r) (vsub p s) := by
    dsimp [cross, vsub]; ring
  rw [hid]; dsimp [cross, vsub, sqDist]
  nlinarith [sq_nonneg ((q.1 - p.1) - (r.2 - q.2)), sq_nonneg ((q.2 - p.2) + (r.1 - q.1)),
             sq_nonneg ((s.1 - r.1) - (p.2 - s.2)), sq_nonneg ((s.2 - r.2) + (p.1 - s.1))]

private theorem not_adj_bnd_deep {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {z o : Fin D.m} (hz : z ∈ DeepSites D) (ho : o ∈ BoundarySites D)
    (hadj : VoronoiAdjacent D.center z o) : False :=
  ((mem_DeepSites_iff D z).mp hz).2 o ho hadj

private theorem fin4_rot_cases (i0 ix : Fin 4) (h : ix ≠ i0) :
    ix = (finRotate 4)^[1] i0 ∨ ix = (finRotate 4)^[2] i0 ∨ ix = (finRotate 4)^[3] i0 := by
  fin_cases i0 <;> fin_cases ix <;>
    first | exact absurd rfl h | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private theorem fin4_all_cases (i0 ix : Fin 4) :
    ix = (finRotate 4)^[0] i0 ∨ ix = (finRotate 4)^[1] i0 ∨
    ix = (finRotate 4)^[2] i0 ∨ ix = (finRotate 4)^[3] i0 := by
  fin_cases i0 <;> fin_cases ix <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

private theorem deg_three_contra_of_three_faces {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {z x y w : Fin D.m} (hzInt : z ∈ D.interiorSites)
    {f1 f2 f3 : D.Face}
    (h1 : (z, x) ∈ directedEdges (positiveTriangle f1) ∧ (y, z) ∈ directedEdges (positiveTriangle f1))
    (h2 : (z, y) ∈ directedEdges (positiveTriangle f2) ∧ (w, z) ∈ directedEdges (positiveTriangle f2))
    (h3 : (z, w) ∈ directedEdges (positiveTriangle f3) ∧ (x, z) ∈ directedEdges (positiveTriangle f3)) :
    False := by
  have hzNb : z ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D z).mp hzInt
  let k := (neighbors D.center z).card
  have hk4 : 4 ≤ k := interior_degree_ge_four D hzInt
  obtain ⟨u, F, hcyc⟩ := exists_cycle (k := k) D.normalizedCover hzNb rfl
  have hFdir (i : Fin k) : directedEdges (positiveTriangle (F i).val) =
      {(z, (u i).val), ((u i).val, (u (finRotate k i)).val), ((u (finRotate k i)).val, z)} := by
    rw [(hcyc i).2, step_edges D.normalizedCover hzNb (u i), (hcyc i).1]
  have hu_inj : Function.Injective (fun i : Fin k => (u i).val) := fun i j h =>
    F.injective (by rw [(hcyc i).2, (hcyc j).2, Subtype.ext h])
  have hu_img : Finset.univ.image (fun i : Fin k => (u i).val) = neighbors D.center z :=
    Finset.eq_of_subset_of_card_le
      (fun q hq => let ⟨i, _, hi⟩ := Finset.mem_image.mp hq; hi ▸ mem_neighbors.mpr (u i).property)
      (by rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin])
  have hstep {p q : Fin D.m} {f : D.Face} (i : Fin k) (hi : (u i).val = p)
      (hp : (z, p) ∈ directedEdges (positiveTriangle f))
      (hq : (q, z) ∈ directedEdges (positiveTriangle f)) (hqz : q ≠ z) :
      (u (finRotate k i)).val = q := by
    have hEq := directed_edge_unique D.normalizedCover _ _ (z, p) (by rw [hFdir i, hi]; simp) hp
    rw [← hEq, hFdir i] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
    rcases hq with ⟨h1', _⟩ | ⟨_, h2'⟩ | ⟨h1', _⟩
    · exact (hqz h1').elim
    · exact ((u (finRotate k i)).property.1 h2').elim
    · exact h1'.symm
  obtain ⟨_, _, h1a, h1b, h1ne, _, _, _⟩ := directed_edge_owners D.normalizedCover f1 h1.1
  obtain ⟨_, _, _, _, h2ne, _, _, _⟩ := directed_edge_owners D.normalizedCover f2 h2.1
  obtain ⟨_, _, _, _, h3ne, _, _, _⟩ := directed_edge_owners D.normalizedCover f3 h3.1
  have hxp : x ≠ z := h1ne.symm
  have hyp : y ≠ z := h2ne.symm
  have hwp : w ≠ z := h3ne.symm
  have hxz := adjacent_of_face D f1 h1ne h1a h1b
  obtain ⟨ix, _, hix⟩ := Finset.mem_image.mp (hu_img.symm ▸ mem_neighbors.mpr hxz)
  have hiy := hstep ix hix h1.1 h1.2 hyp
  have hiw := hstep (finRotate k ix) hiy h2.1 h2.2 hwp
  have hix3 := hstep (finRotate k (finRotate k ix)) hiw h3.1 h3.2 hxp
  have hv := congrArg Fin.val (hu_inj (hix3.trans hix.symm))
  rw [finRotate_val, finRotate_val, finRotate_val, Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod] at hv
  have hlt := ix.isLt
  by_cases c1 : ix.val + 3 < k
  · rw [Nat.mod_eq_of_lt c1] at hv; omega
  · rw [show ix.val + 3 = (ix.val + 3 - k) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega

private theorem star4_verts {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {u : Fin D.m} (huNb : u ∉ unitBoundaryCells D.center) (hdeg : (neighbors D.center u).card = 4) :
    ∃ (nu : Fin 4 → {v : Fin D.m // VoronoiAdjacent D.center u v})
      (F : Fin 4 ≃ {f : D.Face // u ∈ f.val}),
      Function.Injective (fun i => (nu i).val) ∧
      Finset.univ.image (fun i => (nu i).val) = neighbors D.center u ∧
      (∀ i, directedEdges (positiveTriangle (F i).val) =
        {(u, (nu i).val), ((nu i).val, (nu (finRotate 4 i)).val), ((nu (finRotate 4 i)).val, u)}) ∧
      (∀ i, (F i).val.val = {u, (nu i).val, (nu (finRotate 4 i)).val}) := by
  obtain ⟨nu, F, hcyc⟩ := exists_cycle (k := 4) D.normalizedCover huNb hdeg
  have hdir (i : Fin 4) : directedEdges (positiveTriangle (F i).val) =
      {(u, (nu i).val), ((nu i).val, (nu (finRotate 4 i)).val), ((nu (finRotate 4 i)).val, u)} := by
    rw [(hcyc i).2, step_edges D.normalizedCover huNb (nu i), (hcyc i).1]
  have hverts (i : Fin 4) : (F i).val.val = {u, (nu i).val, (nu (finRotate 4 i)).val} := by
    rw [(hcyc i).2,
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover huNb (nu i)).complete_faces, (hcyc i).1]
  have hinj : Function.Injective (fun i : Fin 4 => (nu i).val) := fun i j h =>
    F.injective (by rw [(hcyc i).2, (hcyc j).2, Subtype.ext h])
  have himg : Finset.univ.image (fun i : Fin 4 => (nu i).val) = neighbors D.center u :=
    Finset.eq_of_subset_of_card_le
      (fun w hw => let ⟨i, _, hi⟩ := Finset.mem_image.mp hw; hi ▸ mem_neighbors.mpr (nu i).property)
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hdeg])
  exact ⟨nu, F, hinj, himg, hdir, hverts⟩

/-- **Unconditional `m = 30, B = 16, e1 = 0, q0 = 0` `no00` Pair Exclusion**:
NO adjacent degree-`4` shell pair `(u, v)` sharing a boundary neighbor `oK` and a deep
neighbor `z0` can exist (`8 A₀ - 32/5 ≈ 3.9923 > 3.92 = 98/25`, zero trig, zero `d = 3`). -/
theorem no00_pair_excluded_of_deg4_clean_b16 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB16 : D.B = 16)
    (hClean : oooBoundaryEdges D = ∅)
    {u v : Fin D.m} (hu : u ∈ ShellSites D) (hv : v ∈ ShellSites D)
    (hadj : VoronoiAdjacent D.center u v)
    (hdegU : (neighbors D.center u).card = 4) (hdegV : (neighbors D.center v).card = 4)
    {z0 oK : Fin D.m} (hz0D : z0 ∈ DeepSites D) (hoKB : oK ∈ BoundarySites D)
    (huz0 : VoronoiAdjacent D.center u z0) (hvz0 : VoronoiAdjacent D.center v z0)
    (huoK : VoronoiAdjacent D.center u oK) (hvoK : VoronoiAdjacent D.center v oK) : False := by
  have huI := ShellSites_subset_interior D hu; have hvI := ShellSites_subset_interior D hv
  have hz0I := DeepSites_subset_interior D hz0D
  have huNb : u ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D u).mp huI
  have hvNb : v ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D v).mp hvI
  obtain ⟨nu, F, hnu_inj, hnu_img, hFdir, hFverts⟩ := star4_verts D huNb hdegU
  obtain ⟨nv, G, hnv_inj, hnv_img, hGdir, hGverts⟩ := star4_verts D hvNb hdegV
  obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (hnu_img.symm ▸ mem_neighbors.mpr hadj)
  obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp (hnv_img.symm ▸ mem_neighbors.mpr hadj.symm)
  let r1 (t : ℕ) : Fin 4 := (finRotate 4)^[t] i0
  let r2 (t : ℕ) : Fin 4 := (finRotate 4)^[t] j0
  have hShared1 : (F (r1 0)).val = (G (r2 3)).val :=
    directed_edge_unique D.normalizedCover _ _ (u, v)
      (by rw [hFdir (r1 0), show r1 0 = i0 by rfl, hi0]; simp)
      (by rw [hGdir (r2 3), show finRotate 4 (r2 3) = j0 by fin_cases j0 <;> rfl, hj0]; simp)
  have hShared2 : (F (r1 3)).val = (G (r2 0)).val :=
    directed_edge_unique D.normalizedCover _ _ (v, u)
      (by rw [hFdir (r1 3), show finRotate 4 (r1 3) = i0 by fin_cases i0 <;> rfl, hi0]; simp)
      (by rw [hGdir (r2 0)]; simp [r2, hj0])
  have haEq : (nu (r1 1)).val = (nv (r2 3)).val := by
    have h1 : (v, (nu (r1 1)).val) ∈ directedEdges (positiveTriangle (F (r1 0)).val) := by
      rw [hFdir (r1 0)]; simp [r1, hi0]
    rw [hShared1, hGdir (r2 3), show finRotate 4 (r2 3) = j0 by fin_cases j0 <;> rfl, hj0] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1
    rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact ((nv (r2 3)).property.1 h).elim
    · exact (hadj.1 h.symm).elim
  have hbEq : (nu (r1 3)).val = (nv (r2 1)).val := by
    have h1 : (u, (nv (r2 1)).val) ∈ directedEdges (positiveTriangle (G (r2 0)).val) := by
      rw [hGdir (r2 0)]; simp [r2, hj0]
    rw [← hShared2, hFdir (r1 3), show finRotate 4 (r1 3) = i0 by fin_cases i0 <;> rfl, hi0] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1
    rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h.symm
    · exact ((nu (r1 3)).property.1 h).elim
    · exact (hadj.1 h).elim
  set a := (nu (r1 1)).val; set w1 := (nu (r1 2)).val
  set b := (nu (r1 3)).val; set w2 := (nv (r2 2)).val
  have hZneO : z0 ≠ oK := fun h => (mem_interiorSites_iff D z0).mp hz0I (h ▸ hoKB)
  have hne_aw1 : a ≠ w1 := fun h => by have := hnu_inj h; fin_cases i0 <;> simp [r1] at this
  have hne_bw1 : b ≠ w1 := fun h => by have := hnu_inj h; fin_cases i0 <;> simp [r1] at this
  have hne_aw2 : a ≠ w2 := fun h => by have := hnv_inj (haEq.symm.trans h); fin_cases j0 <;> simp [r2] at this
  have hne_bw2 : b ≠ w2 := fun h => by have := hnv_inj (hbEq.symm.trans h); fin_cases j0 <;> simp [r2] at this
  have hw1_ne_v : w1 ≠ v := fun h => by have := hnu_inj (h.trans hi0.symm); fin_cases i0 <;> simp [r1] at this
  have hw2_ne_u : w2 ≠ u := fun h => by have := hnv_inj (h.trans hj0.symm); fin_cases j0 <;> simp [r2] at this
  have hw1_ne_w2 : w1 ≠ w2 := by
    intro hEq
    have hZ_in : z0 = a ∨ z0 = b ∨ z0 = w1 := by
      obtain ⟨iz, _, hiz⟩ := Finset.mem_image.mp (hnu_img.symm ▸ mem_neighbors.mpr huz0)
      have hni : iz ≠ i0 := fun h =>
        Finset.disjoint_left.mp (disjoint_shell_deep D) hv ((hiz.symm.trans (h ▸ hi0)) ▸ hz0D)
      rcases fin4_rot_cases i0 iz hni with rfl | rfl | rfl
      · exact Or.inl hiz.symm
      · exact Or.inr (Or.inr hiz.symm)
      · exact Or.inr (Or.inl hiz.symm)
    have hO_in : oK = a ∨ oK = b ∨ oK = w1 := by
      obtain ⟨io, _, hio⟩ := Finset.mem_image.mp (hnu_img.symm ▸ mem_neighbors.mpr huoK)
      have hni : io ≠ i0 := fun h => hvNb ((hio.symm.trans (h ▸ hi0)) ▸ hoKB)
      rcases fin4_rot_cases i0 io hni with rfl | rfl | rfl
      · exact Or.inl hio.symm
      · exact Or.inr (Or.inr hio.symm)
      · exact Or.inr (Or.inl hio.symm)
    rcases hZ_in with rfl | rfl | rfl
    · exact deg_three_contra_of_three_faces D hz0I (x := u) (y := v) (w := w1)
        (f1 := (F (r1 0)).val) (f2 := (G (r2 2)).val) (f3 := (F (r1 1)).val)
        ⟨by rw [hFdir (r1 0), show finRotate 4 (r1 0) = r1 1 by rfl, show r1 0 = i0 by rfl, hi0]; simp [a],
         by rw [hFdir (r1 0), show finRotate 4 (r1 0) = r1 1 by rfl, show r1 0 = i0 by rfl, hi0]; simp [a]⟩
        ⟨by rw [hGdir (r2 2), show finRotate 4 (r2 2) = r2 3 by rfl, ← haEq]; simp [a],
         by rw [hGdir (r2 2), show finRotate 4 (r2 2) = r2 3 by rfl, ← haEq, show (nv (r2 2)).val = w1 from hEq.symm]; simp [a]⟩
        ⟨by rw [hFdir (r1 1), show finRotate 4 (r1 1) = r1 2 by rfl]; simp [a]; exact Or.inr (Or.inl rfl),
         by rw [hFdir (r1 1), show finRotate 4 (r1 1) = r1 2 by rfl]; simp [a]⟩
    · exact deg_three_contra_of_three_faces D hz0I (x := u) (y := w1) (w := v)
        (f1 := (F (r1 2)).val) (f2 := (G (r2 1)).val) (f3 := (F (r1 3)).val)
        ⟨by rw [hFdir (r1 2), show finRotate 4 (r1 2) = r1 3 by rfl]; simp [b],
         by rw [hFdir (r1 2), show finRotate 4 (r1 2) = r1 3 by rfl]; simp [b, w1]⟩
        ⟨by rw [hGdir (r2 1), show finRotate 4 (r2 1) = r2 2 by rfl, ← hbEq, show (nv (r2 2)).val = w1 from hEq.symm]; simp [b],
         by rw [hGdir (r2 1), show finRotate 4 (r2 1) = r2 2 by rfl, ← hbEq]; simp [b]⟩
        ⟨by rw [hFdir (r1 3), show finRotate 4 (r1 3) = i0 by fin_cases i0 <;> rfl, hi0]; simp [b],
         by rw [hFdir (r1 3), show finRotate 4 (r1 3) = i0 by fin_cases i0 <;> rfl, hi0]; simp [b]⟩
    · rcases hO_in with rfl | rfl | rfl
      · exact not_adj_bnd_deep D hz0D hoKB (adjacent_of_face D (F (r1 1)).val hne_aw1.symm
          (by rw [hFverts (r1 1), show finRotate 4 (r1 1) = r1 2 by rfl]; simp [w1])
          (by rw [hFverts (r1 1), show finRotate 4 (r1 1) = r1 2 by rfl]; simp [a]))
      · exact not_adj_bnd_deep D hz0D hoKB (adjacent_of_face D (F (r1 2)).val hne_bw1.symm
          (by rw [hFverts (r1 2), show finRotate 4 (r1 2) = r1 3 by rfl]; simp [w1])
          (by rw [hFverts (r1 2), show finRotate 4 (r1 2) = r1 3 by rfl]; simp [b]))
      · exact hZneO rfl
  have hw1_not_nv : ¬ VoronoiAdjacent D.center v w1 := fun hvw1 => by
    obtain ⟨jx, _, hjx⟩ := Finset.mem_image.mp (hnv_img.symm ▸ mem_neighbors.mpr hvw1)
    have hnj : jx ≠ j0 := fun h => (nu (r1 2)).property.1 (hjx.symm.trans (h ▸ hj0)).symm
    rcases fin4_rot_cases j0 jx hnj with rfl | rfl | rfl
    · exact hne_bw1 (hbEq.trans hjx)
    · exact hw1_ne_w2 hjx.symm
    · exact hne_aw1 (haEq.trans hjx)
  have hw2_not_nu : ¬ VoronoiAdjacent D.center u w2 := fun huw2 => by
    obtain ⟨ix, _, hix⟩ := Finset.mem_image.mp (hnu_img.symm ▸ mem_neighbors.mpr huw2)
    have hni : ix ≠ i0 := fun h => (nv (r2 2)).property.1 (hix.symm.trans (h ▸ hi0)).symm
    rcases fin4_rot_cases i0 ix hni with rfl | rfl | rfl
    · exact hne_aw2 hix
    · exact hw1_ne_w2 hix
    · exact hne_bw2 hix
  have hShareAB (x : Fin D.m) (hux : VoronoiAdjacent D.center u x) (hvx : VoronoiAdjacent D.center v x)
      (hxv : x ≠ v) : x = a ∨ x = b := by
    obtain ⟨ix, _, hix⟩ := Finset.mem_image.mp (hnu_img.symm ▸ mem_neighbors.mpr hux)
    have hni : ix ≠ i0 := fun h => hxv (hix.symm.trans (h ▸ hi0))
    rcases fin4_rot_cases i0 ix hni with rfl | rfl | rfl
    · exact Or.inl hix.symm
    · exact (hw1_not_nv (by rwa [← hix] at hvx)).elim
    · exact Or.inr hix.symm
  have hAB_oz : (a = oK ∧ b = z0) ∨ (a = z0 ∧ b = oK) := by
    rcases hShareAB oK huoK hvoK (fun h => hvNb (h ▸ hoKB)) with h1 | h1 <;>
    rcases hShareAB z0 huz0 hvz0 (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hv (h ▸ hz0D)) with h2 | h2
    · exact (hZneO (h2.trans h1.symm)).elim
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
    · exact (hZneO (h2.trans h1.symm)).elim
  have hw1_notB : w1 ∉ BoundarySites D := fun hb =>
    hAB_oz.elim
      (fun ⟨_, hbZ⟩ => not_adj_bnd_deep D (hbZ ▸ hz0D) hb (adjacent_of_face D (F (r1 2)).val hne_bw1
        (by rw [hFverts (r1 2), show finRotate 4 (r1 2) = r1 3 by rfl]; simp [b])
        (by rw [hFverts (r1 2), show finRotate 4 (r1 2) = r1 3 by rfl]; simp [w1])))
      (fun ⟨haZ, _⟩ => not_adj_bnd_deep D (haZ ▸ hz0D) hb (adjacent_of_face D (F (r1 1)).val hne_aw1
        (by rw [hFverts (r1 1), show finRotate 4 (r1 1) = r1 2 by rfl]; simp [a])
        (by rw [hFverts (r1 1), show finRotate 4 (r1 1) = r1 2 by rfl]; simp [w1])))
  have hw2_notB : w2 ∉ BoundarySites D := fun hb =>
    hAB_oz.elim
      (fun ⟨_, hbZ⟩ => not_adj_bnd_deep D (hbZ ▸ hz0D) hb (adjacent_of_face D (G (r2 1)).val hne_bw2
        (by rw [hGverts (r2 1), show finRotate 4 (r2 1) = r2 2 by rfl, ← hbEq]; simp [b])
        (by rw [hGverts (r2 1), show finRotate 4 (r2 1) = r2 2 by rfl]; simp [w2])))
      (fun ⟨haZ, _⟩ => not_adj_bnd_deep D (haZ ▸ hz0D) hb (adjacent_of_face D (G (r2 2)).val hne_aw2
        (by rw [hGverts (r2 2), show finRotate 4 (r2 2) = r2 3 by rfl, ← haEq]; simp [a])
        (by rw [hGverts (r2 2), show finRotate 4 (r2 2) = r2 3 by rfl]; simp [w2])))
  let S₁ : Finset D.Face := Finset.univ.filter fun f => u ∈ f.val
  let S₂ : Finset D.Face := Finset.univ.filter fun f => v ∈ f.val
  have hS1Eq : S₁ = {(F (r1 0)).val, (F (r1 1)).val, (F (r1 2)).val, (F (r1 3)).val} := by
    ext f; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hf => ?_, fun h => by rcases h with rfl | rfl | rfl | rfl <;> exact (F _).property⟩
    let hi := F.symm ⟨f, hf⟩; have hval : (F hi).val = f := congrArg Subtype.val (F.apply_symm_apply ⟨f, hf⟩)
    rcases fin4_all_cases i0 hi with h | h | h | h
    · exact Or.inl (by rw [← hval, h])
    · exact Or.inr (Or.inl (by rw [← hval, h]))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hval, h])))
    · exact Or.inr (Or.inr (Or.inr (by rw [← hval, h])))
  have hS2Eq : S₂ = {(G (r2 0)).val, (G (r2 1)).val, (G (r2 2)).val, (G (r2 3)).val} := by
    ext f; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hf => ?_, fun h => by rcases h with rfl | rfl | rfl | rfl <;> exact (G _).property⟩
    let hi := G.symm ⟨f, hf⟩; have hval : (G hi).val = f := congrArg Subtype.val (G.apply_symm_apply ⟨f, hf⟩)
    rcases fin4_all_cases j0 hi with h | h | h | h
    · exact Or.inl (by rw [← hval, h])
    · exact Or.inr (Or.inl (by rw [← hval, h]))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hval, h])))
    · exact Or.inr (Or.inr (Or.inr (by rw [← hval, h])))
  have hFaceIn (f : D.Face) (hf : f.val ⊆ ({u, v, w1, w2, a, b} : Finset _)) : f ∈ innerFaces D :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.card_le_card (s := f.val ∩ BoundarySites D) (t := {oK}) fun x hx => by
        obtain ⟨hxf, hxb⟩ := Finset.mem_inter.mp hx
        have hm := hf hxf; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (huNb hxb).elim
        · exact (hvNb hxb).elim
        · exact (hw1_notB hxb).elim
        · exact (hw2_notB hxb).elim
        · exact hAB_oz.elim (fun ⟨h, _⟩ => Finset.mem_singleton.mpr h)
            (fun ⟨h, _⟩ => (Finset.disjoint_left.mp (disjoint_boundary_deep D) hxb (h ▸ hz0D)).elim)
        · exact hAB_oz.elim
            (fun ⟨_, h⟩ => (Finset.disjoint_left.mp (disjoint_boundary_deep D) hxb (h ▸ hz0D)).elim)
            (fun ⟨_, h⟩ => Finset.mem_singleton.mpr h)).trans (by simp)⟩
  have hS₆Sub : S₁ ∪ S₂ ⊆ innerFaces D := fun f hf => by
    rcases Finset.mem_union.mp hf with h1 | h2
    · rw [hS1Eq] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl | rfl <;> apply hFaceIn <;> intro x hx <;>
        (rw [hFverts] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx)
      · rcases hx with rfl | rfl | rfl <;> simp [r1, hi0, a]
      · rw [show finRotate 4 (r1 1) = r1 2 by rfl] at hx; rcases hx with rfl | rfl | rfl <;> simp [a, w1]
      · rw [show finRotate 4 (r1 2) = r1 3 by rfl] at hx; rcases hx with rfl | rfl | rfl <;> simp [w1, b]
      · rw [show finRotate 4 (r1 3) = i0 by fin_cases i0 <;> rfl] at hx; rcases hx with rfl | rfl | rfl <;> simp [r1, b, hi0]
    · rw [hS2Eq] at h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl | rfl <;> apply hFaceIn <;> intro x hx <;>
        (rw [hGverts] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx)
      · rw [show finRotate 4 (r2 0) = r2 1 by rfl, show r2 0 = j0 by rfl, hj0, ← hbEq] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      · rw [show finRotate 4 (r2 1) = r2 2 by rfl, ← hbEq] at hx
        rcases hx with rfl | rfl | rfl <;> simp [w2]
      · rw [show finRotate 4 (r2 2) = r2 3 by rfl, ← haEq] at hx
        rcases hx with rfl | rfl | rfl <;> simp [w2]
      · rw [show finRotate 4 (r2 3) = j0 by fin_cases j0 <;> rfl, hj0, ← haEq] at hx
        rcases hx with rfl | rfl | rfl <;> simp
  have hFne (x y : Nat) (hx : x < 4) (hy : y < 4) (hxy : x ≠ y) : (F (r1 x)).val ≠ (F (r1 y)).val := fun h => by
    have hr := F.injective (Subtype.ext h)
    interval_cases x <;> interval_cases y <;>
      first | exact absurd rfl hxy | (fin_cases i0 <;> cases hr)
  have hGne (x y : Nat) (hx : x < 4) (hy : y < 4) (hxy : x ≠ y) : (G (r2 x)).val ≠ (G (r2 y)).val := fun h => by
    have hr := G.injective (Subtype.ext h)
    interval_cases x <;> interval_cases y <;>
      first | exact absurd rfl hxy | (fin_cases j0 <;> cases hr)
  have hIeq : S₁ ∩ S₂ = {(F (r1 0)).val, (F (r1 3)).val} := by
    ext f; constructor
    · intro hf; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hf
      rw [hS1Eq] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
      rcases h1 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hw1_not_nv (adjacent_of_face D (F (r1 1)).val hw1_ne_v.symm (Finset.mem_filter.mp h2).2
          (by rw [hFverts (r1 1), show finRotate 4 (r1 1) = r1 2 by rfl]; simp [w1]))).elim
      · exact (hw1_not_nv (adjacent_of_face D (F (r1 2)).val hw1_ne_v.symm (Finset.mem_filter.mp h2).2
          (by rw [hFverts (r1 2), show finRotate 4 (r1 2) = r1 3 by rfl]; simp [w1]))).elim
      · exact Or.inr rfl
    · intro hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F _).property⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hShared1 ▸ (G _).property⟩⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F _).property⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hShared2 ▸ (G _).property⟩⟩
  have hC1 : S₁.card = 4 := by
    rw [hS1Eq, Finset.card_insert_of_notMem (by simp [hFne 0 1 (by omega) (by omega) (by omega), hFne 0 2 (by omega) (by omega) (by omega), hFne 0 3 (by omega) (by omega) (by omega)]),
        Finset.card_insert_of_notMem (by simp [hFne 1 2 (by omega) (by omega) (by omega), hFne 1 3 (by omega) (by omega) (by omega)]),
        Finset.card_insert_of_notMem (by simp [hFne 2 3 (by omega) (by omega) (by omega)]), Finset.card_singleton]
  have hC2 : S₂.card = 4 := by
    rw [hS2Eq, Finset.card_insert_of_notMem (by simp [hGne 0 1 (by omega) (by omega) (by omega), hGne 0 2 (by omega) (by omega) (by omega), hGne 0 3 (by omega) (by omega) (by omega)]),
        Finset.card_insert_of_notMem (by simp [hGne 1 2 (by omega) (by omega) (by omega), hGne 1 3 (by omega) (by omega) (by omega)]),
        Finset.card_insert_of_notMem (by simp [hGne 2 3 (by omega) (by omega) (by omega)]), Finset.card_singleton]
  have hS₆Card : (S₁ ∪ S₂).card = 6 := by
    have hI : (S₁ ∩ S₂).card = 2 := by rw [hIeq, Finset.card_pair (hFne 0 3 (by omega) (by omega) (by omega))]
    have := Finset.card_union_add_card_inter S₁ S₂; omega
  have hAreaU : (∑ f ∈ S₁ ∪ S₂, area f) =
      (cross (D.center a) (D.center w1) + cross (D.center w1) (D.center b) +
       cross (D.center b) (D.center w2) + cross (D.center w2) (D.center a)) / 2 := by
    have hSumEq : (∑ f ∈ S₁ ∪ S₂, area f) + (∑ f ∈ S₁ ∩ S₂, area f) =
        (∑ f ∈ S₁, area f) + (∑ f ∈ S₂, area f) := Finset.sum_union_inter
    have hSS1 : (∑ f ∈ S₁, area f) =
        area (F (r1 0)).val + area (F (r1 1)).val + area (F (r1 2)).val + area (F (r1 3)).val := by
      rw [hS1Eq, Finset.sum_insert (by simp [hFne 0 1 (by omega) (by omega) (by omega), hFne 0 2 (by omega) (by omega) (by omega), hFne 0 3 (by omega) (by omega) (by omega)]),
          Finset.sum_insert (by simp [hFne 1 2 (by omega) (by omega) (by omega), hFne 1 3 (by omega) (by omega) (by omega)]),
          Finset.sum_insert (by simp [hFne 2 3 (by omega) (by omega) (by omega)]), Finset.sum_singleton]; ring
    have hSS2 : (∑ f ∈ S₂, area f) =
        area (G (r2 0)).val + area (G (r2 1)).val + area (G (r2 2)).val + area (G (r2 3)).val := by
      rw [hS2Eq, Finset.sum_insert (by simp [hGne 0 1 (by omega) (by omega) (by omega), hGne 0 2 (by omega) (by omega) (by omega), hGne 0 3 (by omega) (by omega) (by omega)]),
          Finset.sum_insert (by simp [hGne 1 2 (by omega) (by omega) (by omega), hGne 1 3 (by omega) (by omega) (by omega)]),
          Finset.sum_insert (by simp [hGne 2 3 (by omega) (by omega) (by omega)]), Finset.sum_singleton]; ring
    have hSSI : (∑ f ∈ S₁ ∩ S₂, area f) = area (F (r1 0)).val + area (F (r1 3)).val := by
      rw [hIeq, Finset.sum_pair (hFne 0 3 (by omega) (by omega) (by omega))]
    have hAF0 := face_area_dir_triple D (F (r1 0)).val (by rw [hFdir (r1 0), show finRotate 4 (r1 0) = r1 1 by rfl, show r1 0 = i0 by rfl, hi0])
    have hAF1 := face_area_dir_triple D (F (r1 1)).val (by rw [hFdir (r1 1), show finRotate 4 (r1 1) = r1 2 by rfl])
    have hAF2 := face_area_dir_triple D (F (r1 2)).val (by rw [hFdir (r1 2), show finRotate 4 (r1 2) = r1 3 by rfl])
    have hAF3 := face_area_dir_triple D (F (r1 3)).val (by rw [hFdir (r1 3), show finRotate 4 (r1 3) = i0 by fin_cases i0 <;> rfl, hi0])
    have hAG1 := face_area_dir_triple D (G (r2 1)).val (by rw [hGdir (r2 1), show finRotate 4 (r2 1) = r2 2 by rfl, ← hbEq])
    have hAG2 := face_area_dir_triple D (G (r2 2)).val (by rw [hGdir (r2 2), show finRotate 4 (r2 2) = r2 3 by rfl, ← haEq])
    rw [hSS1, hSS2, hSSI] at hSumEq
    have hA1 : area (F (r1 0)).val = area (G (r2 3)).val := congrArg area hShared1
    have hA2 : area (F (r1 3)).val = area (G (r2 0)).val := congrArg area hShared2
    have h1 : (∑ f ∈ S₁ ∪ S₂, area f) =
        area (F (r1 0)).val + area (F (r1 1)).val + area (F (r1 2)).val +
        area (F (r1 3)).val + area (G (r2 1)).val + area (G (r2 2)).val := by
      linarith
    rw [h1, hAF0, hAF1, hAF2, hAF3, hAG1, hAG2]; dsimp [cross]; ring
  have hd1 := face_sqDist_le_four D (F (r1 1)).val (a := a) (b := w1)
    (by rw [hFverts (r1 1)]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (by rw [hFverts (r1 1), show finRotate 4 (r1 1) = r1 2 by rfl]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hd2 := face_sqDist_le_four D (F (r1 2)).val (a := w1) (b := b)
    (by rw [hFverts (r1 2)]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (by rw [hFverts (r1 2), show finRotate 4 (r1 2) = r1 3 by rfl]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hd3 := face_sqDist_le_four D (G (r2 1)).val (a := b) (b := w2)
    (by rw [hGverts (r2 1), ← hbEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (by rw [hGverts (r2 1), show finRotate 4 (r2 1) = r2 2 by rfl]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hd4 := face_sqDist_le_four D (G (r2 2)).val (a := w2) (b := a)
    (by rw [hGverts (r2 2)]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (by rw [hGverts (r2 2), show finRotate 4 (r2 2) = r2 3 by rfl, ← haEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hInnerUb : innerAreaDeficit D ≤ (98 / 25 : ℝ) * D.rho ^ 2 :=
    (unconditional_e0_innerAreaDeficit_le D hT hClean).1 hm30 hB16
  have hρ : 0 < D.rho := rho_pos D; have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos hρ
  have hA0_gt : (1299 / 1000 : ℝ) < A0 := by
    have hsqrt : (1732 / 1000 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    unfold A0 DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A; linarith
  have hClose (fL fR : D.Face) (p1 p2 q1 q2 : Fin D.m)
      (hp : (p1 = w1 ∧ p2 = z0) ∨ (p1 = z0 ∧ p2 = w1))
      (hq : (q1 = z0 ∧ q2 = w2) ∨ (q1 = w2 ∧ q2 = z0))
      (hLdir : (p1, p2) ∈ directedEdges (positiveTriangle fL))
      (hRdir : (q1, q2) ∈ directedEdges (positiveTriangle fR))
      (hLf1 : fL ∈ S₁) (hRf2 : fR ∈ S₂)
      (hAreaQ : (∑ f ∈ S₁ ∪ S₂, area f) ≤
        (8 * D.rho ^ 2 + sqDist (D.center w1) (D.center z0) + sqDist (D.center z0) (D.center w2)) / 4) : False := by
    obtain ⟨_, _, hp1L, hp2L, hpne, _, _, _⟩ := directed_edge_owners D.normalizedCover fL hLdir
    obtain ⟨_, _, hq1R, hq2R, hqne, _, _, _⟩ := directed_edge_owners D.normalizedCover fR hRdir
    have hz_ne_w1 : z0 ≠ w1 := hp.elim (fun ⟨h1, h2⟩ => h2 ▸ h1 ▸ hpne.symm) (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hpne)
    have hz_ne_w2 : z0 ≠ w2 := hq.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hqne) (fun ⟨h1, h2⟩ => h2 ▸ h1 ▸ hqne.symm)
    have hzL : z0 ∈ fL.val := hp.elim (fun ⟨_, h⟩ => h ▸ hp2L) (fun ⟨h, _⟩ => h ▸ hp1L)
    have hw1L : w1 ∈ fL.val := hp.elim (fun ⟨h, _⟩ => h ▸ hp1L) (fun ⟨_, h⟩ => h ▸ hp2L)
    have hzR : z0 ∈ fR.val := hq.elim (fun ⟨h, _⟩ => h ▸ hq1R) (fun ⟨_, h⟩ => h ▸ hq2R)
    have hw2R : w2 ∈ fR.val := hq.elim (fun ⟨_, h⟩ => h ▸ hq2R) (fun ⟨h, _⟩ => h ▸ hq1R)
    obtain ⟨gL, hgLne, hzGL, hw1GL⟩ := interior_edge_second_face_of_mem D hz0I fL hzL hw1L hz_ne_w1
    obtain ⟨gR, hgRne, hzGR, hw2GR⟩ := interior_edge_second_face_of_mem D hz0I fR hzR hw2R hz_ne_w2
    have hFace3 {x y z : Fin D.m} {g : D.Face} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
        (hx : x ∈ g.val) (hy : y ∈ g.val) (hz : z ∈ g.val) : g.val = {x, y, z} :=
      (Finset.eq_of_subset_of_card_le (fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption)
        (by rw [g.card, Finset.card_insert_of_notMem (by simp [hxy, hxz]),
                Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton])).symm
    have hNotS6L : gL ∉ S₁ ∪ S₂ := fun hm => by
      rcases Finset.mem_union.mp hm with h1 | h2
      · have hEqG : gL.val = fL.val := Finset.eq_of_subset_of_card_le (fun q hq' => by
          have hne_uz : u ≠ z0 := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hu (by rwa [h])
          rw [hFace3 hne_uz (nu (r1 2)).property.1 hz_ne_w1 (Finset.mem_filter.mp h1).2 hzGL hw1GL] at hq'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
          rcases hq' with rfl | rfl | rfl
          · exact (Finset.mem_filter.mp hLf1).2
          · exact hzL
          · exact hw1L) (by rw [gL.card, fL.card])
        exact hgLne (Subtype.ext hEqG)
      · exact hw1_not_nv (adjacent_of_face D gL hw1_ne_v.symm (Finset.mem_filter.mp h2).2 hw1GL)
    have hNotS6R : gR ∉ S₁ ∪ S₂ := fun hm => by
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact hw2_not_nu (adjacent_of_face D gR hw2_ne_u.symm (Finset.mem_filter.mp h1).2 hw2GR)
      · have hEqG : gR.val = fR.val := Finset.eq_of_subset_of_card_le (fun q hq' => by
          have hne_vz : v ≠ z0 := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hv (by rwa [h])
          rw [hFace3 hne_vz (nv (r2 2)).property.1 hz_ne_w2 (Finset.mem_filter.mp h2).2 hzGR hw2GR] at hq'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
          rcases hq' with rfl | rfl | rfl
          · exact (Finset.mem_filter.mp hRf2).2
          · exact hzR
          · exact hw2R) (by rw [gR.card, fR.card])
        exact hgRne (Subtype.ext hEqG)
    by_cases hEqG : gL = gR
    · have hw12 := face_sqDist_le_four D gL hw1GL (hEqG ▸ hw2GR)
      have hT1 := tri_area_le_174_of_sqDist_le_four (D.center a) (D.center w1) (D.center w2) hρ.le hd1 hw12 hd4
      have hT2 := tri_area_le_174_of_sqDist_le_four (D.center b) (D.center w2) (D.center w1) hρ.le
        hd3 (by rwa [sqDist_symm_pt]) hd2
      have hSplit : (cross (D.center a) (D.center w1) + cross (D.center w1) (D.center b) +
          cross (D.center b) (D.center w2) + cross (D.center w2) (D.center a)) / 2 =
          cross (vsub (D.center w1) (D.center a)) (vsub (D.center w2) (D.center a)) / 2 +
          cross (vsub (D.center w2) (D.center b)) (vsub (D.center w1) (D.center b)) / 2 := by
        dsimp [cross, vsub]; ring
      have hDef : (6 * A0 - 348 / 100) * D.rho ^ 2 ≤ innerAreaDeficit D :=
        calc (6 * A0 - 348 / 100) * D.rho ^ 2
            ≤ ∑ f ∈ S₁ ∪ S₂, (A0 * D.rho ^ 2 - area f) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, hS₆Card, nsmul_eq_mul, hAreaU, hSplit]
              have := le_abs_self (cross (vsub (D.center w1) (D.center a)) (vsub (D.center w2) (D.center a)))
              have := le_abs_self (cross (vsub (D.center w2) (D.center b)) (vsub (D.center w1) (D.center b)))
              push_cast; linarith
          _ ≤ innerAreaDeficit D := Finset.sum_le_sum_of_subset_of_nonneg hS₆Sub
              fun f _ _ => face_deficit_nonneg D.normalizedCover f
      nlinarith
    · obtain ⟨hL0, hL4, hLA⟩ := face_area_le_capFn_mul_rho_sq D gL hz_ne_w1.symm hw1GL hzGL
      obtain ⟨hR0, hR4, hRA⟩ := face_area_le_capFn_mul_rho_sq D gR hz_ne_w2 hzGR hw2GR
      have hLB := capFn_add_quarter_le_22_10 hL0.le hL4
      have hRB := capFn_add_quarter_le_22_10 hR0.le hR4
      have hDisj : Disjoint (S₁ ∪ S₂) ({gL, gR} : Finset D.Face) := Finset.disjoint_left.mpr fun f hf hfg => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hfg
        exact hfg.elim (fun h => hNotS6L (h ▸ hf)) (fun h => hNotS6R (h ▸ hf))
      have hSumLe : (∑ f ∈ S₁ ∪ S₂, (A0 * D.rho ^ 2 - area f)) +
          (A0 * D.rho ^ 2 - area gL) + (A0 * D.rho ^ 2 - area gR) ≤ innerAreaDeficit D := by
        have hSub : (S₁ ∪ S₂) ∪ {gL, gR} ⊆ innerFaces D := Finset.union_subset hS₆Sub (fun f hf => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          exact hf.elim (· ▸ mem_innerFaces_of_deep D hz0D gL hzGL)
            (· ▸ mem_innerFaces_of_deep D hz0D gR hzGR))
        have hU := Finset.sum_le_sum_of_subset_of_nonneg hSub fun f _ _ => face_deficit_nonneg D.normalizedCover f
        change (∑ f ∈ (S₁ ∪ S₂) ∪ {gL, gR}, (A0 * D.rho ^ 2 - area f)) ≤ innerAreaDeficit D at hU
        rw [Finset.sum_union hDisj, Finset.sum_pair hEqG, ← add_assoc] at hU
        exact hU
      have hS6Def : (∑ f ∈ S₁ ∪ S₂, (A0 * D.rho ^ 2 - area f)) =
          6 * A0 * D.rho ^ 2 - ∑ f ∈ S₁ ∪ S₂, area f := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hS₆Card, nsmul_eq_mul]; push_cast; ring
      have hLmul : capFn (sqDist (D.center w1) (D.center z0) / D.rho ^ 2) * D.rho ^ 2 +
          sqDist (D.center w1) (D.center z0) / 4 ≤ (22 / 10 : ℝ) * D.rho ^ 2 := by
        have := mul_le_mul_of_nonneg_right hLB hρ2.le; field_simp [hρ2.ne'] at this; linarith
      have hRmul : capFn (sqDist (D.center z0) (D.center w2) / D.rho ^ 2) * D.rho ^ 2 +
          sqDist (D.center z0) (D.center w2) / 4 ≤ (22 / 10 : ℝ) * D.rho ^ 2 := by
        have := mul_le_mul_of_nonneg_right hRB hρ2.le; field_simp [hρ2.ne'] at this; linarith
      rw [hS6Def] at hSumLe; nlinarith
  rcases hAB_oz with ⟨_, hbZ⟩ | ⟨haZ, _⟩
  · exact hClose (F (r1 2)).val (G (r2 1)).val w1 z0 z0 w2 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (by rw [hFdir (r1 2), show finRotate 4 (r1 2) = r1 3 by rfl, ← hbZ]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (by rw [hGdir (r2 1), show finRotate 4 (r2 1) = r2 2 by rfl, ← hbEq, ← hbZ]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F _).property⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G _).property⟩)
      (by rw [hAreaU]; have hq := shoelace_quad_quarter (D.center a) (D.center w1) (D.center b) (D.center w2)
          rw [hbZ] at hq ⊢; linarith [hd1, hd4])
  · exact hClose (F (r1 1)).val (G (r2 2)).val z0 w1 w2 z0 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (by rw [hFdir (r1 1), show finRotate 4 (r1 1) = r1 2 by rfl, ← haZ]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (by rw [hGdir (r2 2), show finRotate 4 (r2 2) = r2 3 by rfl, ← haEq, ← haZ]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F _).property⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G _).property⟩)
      (by rw [hAreaU]; have hq := shoelace_quad_quarter (D.center a) (D.center w1) (D.center b) (D.center w2)
          rw [haZ] at hq ⊢
          rw [sqDist_symm_pt (D.center z0) (D.center w1), sqDist_symm_pt (D.center w2) (D.center z0)] at hq
          linarith [hd2, hd3])

private theorem ownerStep_cyclic_diff {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (k0 k1 : Fin D.B) :
    let m := (k1.val + D.B - k0.val) % D.B
    m < D.B ∧ ownerStep D m k0 = k1 := by
  refine ⟨Nat.mod_lt _ D.boundary.count_pos, ?_⟩
  apply Fin.ext; rw [ownerStep_val]; have h0 := k0.isLt; have h1 := k1.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show k0.val + (k1.val + D.B - k0.val) = k1.val + D.B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt h1]

private theorem shell_deg4_and_unique_bnd_of_zeroFan_int3
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hClean : oooBoundaryEdges D = ∅) (hPure : pureShellSites D = ∅)
    {s : Fin D.m} (hs : s ∈ ShellSites D) (hInt3 : interiorNeighborCount D s = 3)
    (hFan0 : fanDegree D s = 0) :
    (neighbors D.center s).card = 4 ∧
    ∃! o : Fin D.m, o ∈ BoundarySites D ∧ VoronoiAdjacent D.center s o := by
  have hsI := ShellSites_subset_interior D hs
  have hSplit : (neighbors D.center s).card =
      interiorNeighborCount D s + (neighbors D.center s ∩ BoundarySites D).card := by
    have hU : neighbors D.center s =
        (neighbors D.center s ∩ D.interiorSites) ∪ (neighbors D.center s ∩ BoundarySites D) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hx => if hb : x ∈ BoundarySites D then Or.inr ⟨hx, hb⟩
          else Or.inl ⟨hx, (mem_interiorSites_iff D x).mpr hb⟩, fun h => h.elim (·.1) (·.1)⟩
    have hDisj : Disjoint (neighbors D.center s ∩ D.interiorSites)
        (neighbors D.center s ∩ BoundarySites D) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        (mem_interiorSites_iff D x).mp (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    conv_lhs => rw [hU]
    rw [Finset.card_union_of_disjoint hDisj]; rfl
  obtain ⟨_, o0, ho0B, hadj0⟩ := (mem_ShellSites_iff D s).mp hs
  obtain ⟨k0, rfl⟩ := (mem_BoundarySites_iff D o0).mp ho0B
  have hBndCard1 : (neighbors D.center s ∩ BoundarySites D).card = 1 := by
    by_contra hNe
    have hGe2 : 2 ≤ (neighbors D.center s ∩ BoundarySites D).card := by
      have : 1 ≤ (neighbors D.center s ∩ BoundarySites D).card :=
        Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj0, D.boundary.owner_boundary k0⟩⟩
      omega
    obtain ⟨o1, ho1M, ho1Ne⟩ := Finset.exists_mem_ne (by omega : 1 < (neighbors D.center s ∩ BoundarySites D).card)
      (D.boundary.owner k0)
    obtain ⟨k1, rfl⟩ := (mem_BoundarySites_iff D o1).mp (Finset.mem_inter.mp ho1M).2
    have hadj1 : VoronoiAdjacent D.center s (D.boundary.owner k1) := mem_neighbors.mp (Finset.mem_inter.mp ho1M).1
    have hEx : ∃ mm : ℕ, 1 ≤ mm ∧ mm + 12 ≤ D.B ∧
        ∃ a : Fin D.B, VoronoiAdjacent D.center (D.boundary.owner a) s ∧
          VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D mm a)) := by
      have hdiff := ownerStep_cyclic_diff D k0 k1
      set m := (k1.val + D.B - k0.val) % D.B
      have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        exact ho1Ne (congrArg D.boundary.owner (hm0 ▸ hdiff.2).symm)
      have hadjM : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D m k0)) := hdiff.2.symm ▸ hadj1
      have hsp := bridge_short_span_le D hT k0 hdiff.1 hadj0.symm hadjM
      by_cases hle : m ≤ D.B - m
      · exact ⟨m, hm1, by omega, k0, hadj0.symm, hadjM⟩
      · refine ⟨D.B - m, by omega, by omega, k1, hadj1.symm, ?_⟩
        have hstep : ownerStep D (D.B - m) k1 = k0 := by
          rw [← hdiff.2, ownerStep_add, show m + (D.B - m) = D.B by omega]
          apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt k0.isLt]
        exact hstep.symm ▸ hadj0
    let mm := Nat.find hEx
    obtain ⟨hm1, hm12, a, ha1, ha2⟩ := Nat.find_spec hEx
    by_cases hmEq1 : mm = 1
    · have hst1 : ownerStep D 1 a = D.boundary.next a := by apply Fin.ext; rw [ownerStep_val]; rfl
      have hbnd : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (D.boundary.next a)) :=
        boundary_next_adjacent D a
      obtain ⟨f, hfVal⟩ := three_cycle_is_face (D := D) hbnd (by rw [← hst1, ← hmEq1]; exact ha2.symm) ha1.symm
      have hfEq := boundaryEdgeFace_unique D a (by rw [hfVal]; simp) (by rw [hfVal]; simp)
      have hsApex : boundaryEdgeApex D a = s := by
        have hsp := boundaryEdgeApex_spec D a
        have hm : boundaryEdgeApex D a ∈ ({D.boundary.owner a, D.boundary.owner (D.boundary.next a), s} : Finset _) :=
          hfVal ▸ hfEq.symm ▸ hsp.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (hsp.2.1 h).elim
        · exact (hsp.2.2 h).elim
        · exact h
      have hpos : 0 < fanDegree D s :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hsApex⟩⟩
      omega
    · have hmGe2 : 2 ≤ mm := by omega
      obtain ⟨S, hSub, hICl, _, _, _, hDir, _, hIle1, _, _, _⟩ :=
        bridge_insideSites_card_le_one D hT a hm1 hm12 hsI ha1 ha2
      have hEdgeS : (s, D.boundary.owner a) ∈ directedBoundaryOf D S := by rw [hDir]; simp
      unfold directedBoundaryOf DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges at hEdgeS
      obtain ⟨fS, hfS, hdirS⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hEdgeS).1
      obtain ⟨_, _, hsF, haF, _, _, _, _⟩ := directed_edge_owners D.normalizedCover fS hdirS
      obtain ⟨w, hwF, hws, hwa⟩ := face_exists_third_label fS s (D.boundary.owner a)
      have hwMem := hSub fS hfS hwF
      let I : Finset (Fin D.m) := (D.interiorSites.erase s).filter (fun v => ∃ f ∈ S, v ∈ f.val)
      have hwI : w ∈ I := by
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hwMem
        rcases hwMem with (rfl | ⟨t, rfl⟩) | hInI
        · exact (hws rfl).elim
        · by_cases ht0 : t.val = 0
          · have : ownerStep D t.val a = a := by
              rw [ht0]; apply Fin.ext; rw [ownerStep_val, Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
            exact (hwa (congrArg D.boundary.owner this)).elim
          · by_cases htM : t.val = mm
            · have hadjOO := adjacent_of_face D fS (fun h => hwa h.symm) haF (htM ▸ hwF)
              have h7 := seven_le_boundary D
              rcases no_oo_chord_of_clean D hT hClean hadjOO with h1 | h2
              · have hv := congrArg Fin.val h1; rw [ownerStep_val, htM] at hv
                have hal := a.isLt
                change (a.val + mm) % D.B = (a.val + 1) % D.B at hv
                by_cases c1 : a.val + mm < D.B
                · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt (by omega)] at hv; omega
                · by_cases c2' : a.val + 1 < D.B
                  · rw [show a.val + mm = (a.val + mm - D.B) + D.B by omega, Nat.add_mod_right,
                        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2'] at hv; omega
                  · rw [show a.val + mm = (a.val + mm - D.B) + D.B by omega, Nat.add_mod_right,
                        Nat.mod_eq_of_lt (by omega), show a.val + 1 = D.B by omega, Nat.mod_self] at hv; omega
              · have hv := congrArg Fin.val h2; rw [htM] at hv
                change a.val = ((ownerStep D mm a).val + 1) % D.B at hv
                rw [ownerStep_val, Nat.mod_add_mod, Nat.add_assoc] at hv
                have hal := a.isLt
                by_cases c1 : a.val + (mm + 1) < D.B
                · rw [Nat.mod_eq_of_lt c1] at hv; omega
                · rw [show a.val + (mm + 1) = (a.val + (mm + 1) - D.B) + D.B by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
            · have hsw := adjacent_of_face D fS hws.symm hsF hwF
              exact (Nat.find_min hEx (show t.val < mm by omega)
                ⟨by omega, by omega, a, ha1, hsw⟩).elim
        · exact hInI
      have hIEq : I = {w} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hwI, fun x hx => by
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (le_antisymm hIle1 (Finset.card_pos.mpr ⟨w, hwI⟩))
        have hx' : x ∈ ({y} : Finset _) := hy ▸ hx
        have hw' : w ∈ ({y} : Finset _) := hy ▸ hwI
        exact (Finset.mem_singleton.mp hx').trans (Finset.mem_singleton.mp hw').symm⟩
      have hwInt := (Finset.mem_erase.mp (Finset.mem_filter.mp hwI).1).2
      have hwSh : w ∈ ShellSites D := (mem_ShellSites_iff D w).mpr
        ⟨hwInt, D.boundary.owner a, D.boundary.owner_boundary a, adjacent_of_face D fS hwa hwF haF⟩
      have hwPure : w ∈ pureShellSites D := Finset.mem_filter.mpr ⟨hwSh, fun z hzD hzw => by
        obtain ⟨fw, h1, h2⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hzw)
        have htouch := (touch_iff fw (edgeOfAdjacent hzw)).mpr ⟨h1, h2⟩
        have hwf : w ∈ fw.val := htouch (by simp [edgeOfAdjacent])
        have hzf : z ∈ fw.val := htouch (by simp [edgeOfAdjacent])
        have hzM : z ∈ _ ∪ I := hSub fw (hICl w hwI fw hwf) hzf
        rw [hIEq] at hzM
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_singleton] at hzM
        rcases hzM with (rfl | ⟨t, rfl⟩) | rfl
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs hzD
        · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hzD
        · exact hzw.1 rfl⟩
      rw [hPure] at hwPure; exact Finset.notMem_empty w hwPure
  refine ⟨by omega, D.boundary.owner k0, ⟨D.boundary.owner_boundary k0, hadj0⟩, fun o ⟨hoB, hoA⟩ => ?_⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hBndCard1
  exact (Finset.mem_singleton.mp (hx ▸ Finset.mem_inter.mpr ⟨mem_neighbors.mpr hoA, hoB⟩)).trans
    (Finset.mem_singleton.mp (hx ▸ Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj0, D.boundary.owner_boundary k0⟩)).symm

/-- **Unconditional `md[19] zOnly` `hNoOrd00`** matching the exact
`CyclicDPAutoMode.cleanOrd.hNoOrd00` predicate (note: `CyclicDP.WitnessTables.K3WeightedGeoRow.ofClean`
demands the strictly stronger `zeroFanCount D ≤ 1`, flagged honestly in the summary). -/
theorem md19_z_noOrd00_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hB16 : D.B = 16)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    {K : Nat} (hK : shellCount D = K) (skShift : Nat) (mirror : Bool)
    (hShell : Array Nat) (hHShell : hShell = canonicalDihedralHShell D hT ha0 hK skShift mirror) :
    ¬ ∃ i < K,
      (canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 = 0 ∧
      hShell.getD i 0 = 3 ∧
      (canonicalDihedralWord D hT ha0 hK skShift mirror).getD ((i + 1) % K) 0 = 0 ∧
      hShell.getD ((i + 1) % K) 0 = 3 := by
  rintro ⟨i, hi, hg1, hh1, hg2, hh2⟩
  have hClean : oooBoundaryEdges D = ∅ :=
    DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  have hPure : pureShellSites D = ∅ := Finset.card_eq_zero.mp (by
    have h := pureShell_pocket_conservation_of_cover D hT hm30; omega)
  have hKPos : 0 < K := Nat.zero_lt_of_lt hi
  let P := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
  let ring := dihedralShellRing D hKPos (fun s : Fin K => shellRing P (s.cast hK.symm)) skShift mirror
  let u := ring ⟨i, hi⟩; let v := ring ⟨(i + 1) % K, Nat.mod_lt _ hKPos⟩
  have huS : u ∈ ShellSites D := (Finset.mem_inter.mp (P.vertex_mem _)).2
  have hvS : v ∈ ShellSites D := (Finset.mem_inter.mp (P.vertex_mem _)).2
  have hfg1 : fanDegree D u = 0 := by rwa [canonicalDihedralWord_getD D hT ha0 hK skShift mirror hi] at hg1
  have hfg2 : fanDegree D v = 0 := by
    rwa [canonicalDihedralWord_getD D hT ha0 hK skShift mirror (Nat.mod_lt _ hKPos)] at hg2
  have hi1 : interiorNeighborCount D u = 3 := by
    rw [hHShell, canonicalDihedralHShell_getD D hT ha0 hK skShift mirror hi] at hh1; exact hh1
  have hi2 : interiorNeighborCount D v = 3 := by
    rw [hHShell, canonicalDihedralHShell_getD D hT ha0 hK skShift mirror (Nat.mod_lt _ hKPos)] at hh2; exact hh2
  obtain ⟨hdegU, oU, ⟨hoUB, hoUA⟩, hUniqU⟩ := shell_deg4_and_unique_bnd_of_zeroFan_int3 D hT hClean hPure huS hi1 hfg1
  obtain ⟨hdegV, oV, ⟨hoVB, hoVA⟩, hUniqV⟩ := shell_deg4_and_unique_bnd_of_zeroFan_int3 D hT hClean hPure hvS hi2 hfg2
  have hSzP : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
  have huv : VoronoiAdjacent D.center u v := by
    cases mirror with
    | false =>
      let idx := ((dihedralShellIdx hKPos skShift false ⟨i, hi⟩).cast hK.symm).cast (centralPatch_size_eq_shellCount P).symm
      have hNext : finRotate P.size idx =
          ((dihedralShellIdx hKPos skShift false ⟨(i + 1) % K, Nat.mod_lt _ hKPos⟩).cast hK.symm).cast
            (centralPatch_size_eq_shellCount P).symm := by
        apply Fin.ext; rw [finRotate_val]; dsimp [idx, dihedralShellIdx]; rw [hSzP]
        rw [Nat.add_mod ((skShift + i) % K) 1 K, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
            Nat.add_mod skShift ((i + 1) % K) K, Nat.mod_mod, ← Nat.add_mod]
      obtain ⟨_, _, h1, h2, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover _ (hNext ▸ P.inside_edge idx)
      exact adjacent_of_face D _ hne h1 h2
    | true =>
      let idx := ((dihedralShellIdx hKPos skShift true ⟨(i + 1) % K, Nat.mod_lt _ hKPos⟩).cast hK.symm).cast
        (centralPatch_size_eq_shellCount P).symm
      have hNext : finRotate P.size idx =
          ((dihedralShellIdx hKPos skShift true ⟨i, hi⟩).cast hK.symm).cast (centralPatch_size_eq_shellCount P).symm := by
        apply Fin.ext; rw [finRotate_val]; dsimp [idx, dihedralShellIdx]; rw [hSzP]
        have hs : skShift % K < K := Nat.mod_lt _ hKPos
        by_cases hlast : i + 1 = K
        · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_add_mod,
              show skShift % K + K + 1 = (skShift % K + 1) + K by omega, Nat.add_mod_right,
              show skShift % K + K - i = skShift % K + 1 by omega]
        · rw [Nat.mod_eq_of_lt (by omega : i + 1 < K), Nat.mod_add_mod,
              show skShift % K + K - (i + 1) + 1 = skShift % K + K - i by omega]
      obtain ⟨_, _, h1, h2, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover _ (hNext ▸ P.inside_edge idx)
      exact (adjacent_of_face D _ hne h1 h2).symm
  have hnbU : u ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D u).mp (ShellSites_subset_interior D huS)
  obtain ⟨nu, F, hnu_inj, hnu_img, _, hFverts⟩ := star4_verts D hnbU hdegU
  obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (hnu_img.symm ▸ mem_neighbors.mpr huv)
  let r (t : ℕ) : Fin 4 := (finRotate 4)^[t] i0
  have hRsucc (t : ℕ) : finRotate 4 (r t) = r (t + 1) := (Function.iterate_succ_apply' (finRotate 4) t i0).symm
  have hAdjStep (t : ℕ) : VoronoiAdjacent D.center (nu (r t)).val (nu (r (t + 1))).val :=
    adjacent_of_face D (F (r t)).val
      (fun h => by
        have := hnu_inj h; rw [← hRsucc t] at this
        revert this; generalize r t = x; fin_cases x <;> decide)
      (by rw [hFverts (r t)]; simp)
      (by rw [hFverts (r t), hRsucc t]; simp)
  have hAllN (x : Fin D.m) (hux : VoronoiAdjacent D.center u x) :
      x = v ∨ x = (nu (r 1)).val ∨ x = (nu (r 2)).val ∨ x = (nu (r 3)).val := by
    obtain ⟨ix, _, hix⟩ := Finset.mem_image.mp (hnu_img.symm ▸ mem_neighbors.mpr hux)
    have : ix = i0 ∨ ix = r 1 ∨ ix = r 2 ∨ ix = r 3 := by fin_cases i0 <;> fin_cases ix <;> simp [r]
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl (hix.symm.trans hi0)
    · exact Or.inr (Or.inl hix.symm)
    · exact Or.inr (Or.inr (Or.inl hix.symm))
    · exact Or.inr (Or.inr (Or.inr hix.symm))
  have hNoPureU (h1 : (nu (r 1)).val ∉ DeepSites D) (h2 : (nu (r 2)).val ∉ DeepSites D)
      (h3 : (nu (r 3)).val ∉ DeepSites D) : False := by
    have : u ∈ pureShellSites D := Finset.mem_filter.mpr ⟨huS, fun z hz hzu => by
      rcases hAllN z hzu with rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hvS hz
      · exact h1 hz
      · exact h2 hz
      · exact h3 hz⟩
    rw [hPure] at this; exact Finset.notMem_empty u this
  have hOcases : oU = (nu (r 1)).val ∨ oU = (nu (r 3)).val := by
    rcases hAllN oU hoUA with hvEq | h1 | h2 | h3
    · exact ((mem_interiorSites_iff D v).mp (ShellSites_subset_interior D hvS) (hvEq ▸ hoUB)).elim
    · exact Or.inl h1
    · exfalso
      have hn1 : (nu (r 1)).val ∉ DeepSites D := fun hd => not_adj_bnd_deep D hd hoUB (h2 ▸ hAdjStep 1)
      have hn3 : (nu (r 3)).val ∉ DeepSites D := fun hd => not_adj_bnd_deep D hd hoUB (h2 ▸ (hAdjStep 2).symm)
      exact hNoPureU hn1 (fun hd => Finset.disjoint_left.mp (disjoint_boundary_deep D) hoUB (h2 ▸ hd)) hn3
    · exact Or.inr h3
  rcases hOcases with ho1 | ho3
  · have hOeq : oU = oV := hUniqV oU ⟨hoUB, by
      have h : VoronoiAdjacent D.center (nu i0).val (nu (r 1)).val := hAdjStep 0
      rwa [hi0, ← ho1] at h⟩
    have hzD : (nu (r 3)).val ∈ DeepSites D := by
      by_contra hND
      exact hNoPureU (fun hd => Finset.disjoint_left.mp (disjoint_boundary_deep D) hoUB (ho1 ▸ hd))
        (fun hd => not_adj_bnd_deep D hd hoUB (ho1 ▸ (hAdjStep 1).symm)) hND
    have hvr3 : VoronoiAdjacent D.center v (nu (r 3)).val := by
      have h := hAdjStep 3; rw [show r 4 = i0 by fin_cases i0 <;> rfl, hi0] at h; exact h.symm
    exact no00_pair_excluded_of_deg4_clean_b16 D hT hm30 hB16 hClean huS hvS huv hdegU hdegV
      hzD hoUB (nu (r 3)).property hvr3 hoUA (hOeq ▸ hoVA)
  · have hOeq : oU = oV := hUniqV oU ⟨hoUB, by
      have h := hAdjStep 3; rw [show r 4 = i0 by fin_cases i0 <;> rfl, hi0, ← ho3] at h; exact h.symm⟩
    have hzD : (nu (r 1)).val ∈ DeepSites D := by
      by_contra hND
      exact hNoPureU hND
        (fun hd => not_adj_bnd_deep D hd hoUB (ho3 ▸ hAdjStep 2))
        (fun hd => Finset.disjoint_left.mp (disjoint_boundary_deep D) hoUB (ho3 ▸ hd))
    exact no00_pair_excluded_of_deg4_clean_b16 D hT hm30 hB16 hClean huS hvS huv hdegU hdegV
      hzD hoUB (nu (r 1)).property (hi0 ▸ hAdjStep 0) hoUA (hOeq ▸ hoVA)

/-- **Unconditional `m = 30, e1 = 1, q0 = 0` `no00` Pair Exclusion** (for `md[78, 136]`). -/
theorem excisedEar_noOrd00_pair_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    {u v : Fin D.m} (hu : u ∈ ShellSites D) (hv : v ∈ ShellSites D)
    (hadj : VoronoiAdjacent D.center u v)
    (hdegU : (neighbors D.center u).card = 4) (hdegV : (neighbors D.center v).card = 4)
    (hInU : ∀ f : D.Face, u ∈ f.val → f ∈ innerFaces D)
    (hInV : ∀ f : D.Face, v ∈ f.val → f ∈ innerFaces D) : False :=
  no00_pair_excluded_of_deg4_inner D hT (deepGraphConnected_of_m30 D hT hm30) hq0
    (Or.inr (Or.inr (by omega))) hu hv hadj hdegU hdegV hInU hInV

/-! ### Section 3: Unconditional `md[78, 136]` `e1 = 1` Profile Extraction & `md[21,22,68,69,79]` -/

private theorem centralFaces_card_partition' {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (centralFaces D).card =
      (sssFaces D).card + (dssFaces D).card + (ddsFaces D).card + (dddFaces D).card := by
  have hSubD {S : Finset D.Face} (hpos : ∀ f ∈ S, 1 ≤ (f.val ∩ DeepSites D).card) : S ⊆ centralFaces D :=
    fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (hpos f hf)
      by_cases hzv : z = v
      · exact DeepSites_subset_interior D (hzv ▸ (Finset.mem_inter.mp hz).2)
      · rcases site_trichotomy D v with hb | hsh | hd
        · exact (not_adj_bnd_deep D (Finset.mem_inter.mp hz).2 hb
            (adjacent_of_face D f hzv (Finset.mem_inter.mp hz).1 hv)).elim
        · exact ShellSites_subset_interior D hsh
        · exact DeepSites_subset_interior D hd⟩
  have hEq : centralFaces D = sssFaces D ∪ dssFaces D ∪ ddsFaces D ∪ dddFaces D := by
    ext f; constructor
    · intro hf
      have hle : (f.val ∩ DeepSites D).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans f.card.le
      simp only [Finset.mem_union, sssFaces, dssFaces, ddsFaces, dddFaces, Finset.mem_filter]
      have : (f.val ∩ DeepSites D).card = 0 ∨ (f.val ∩ DeepSites D).card = 1 ∨
          (f.val ∩ DeepSites D).card = 2 ∨ (f.val ∩ DeepSites D).card = 3 := by omega
      rcases this with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨hf, h⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨Finset.mem_univ _, h⟩))
      · exact Or.inl (Or.inr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr ⟨Finset.mem_univ _, h⟩
    · intro hf; rcases Finset.mem_union.mp hf with h123 | h4
      · rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · exact hSubD (fun g hg => by rw [(Finset.mem_filter.mp hg).2]) h2
        · exact hSubD (fun g hg => by rw [(Finset.mem_filter.mp hg).2]; omega) h3
      · exact hSubD (fun g hg => by rw [(Finset.mem_filter.mp hg).2]; omega) h4
  have hD (a b : ℕ) (hab : a ≠ b) (A B : Finset D.Face)
      (hA : ∀ f ∈ A, (f.val ∩ DeepSites D).card = a)
      (hB : ∀ f ∈ B, (f.val ∩ DeepSites D).card = b) : Disjoint A B :=
    Finset.disjoint_left.mpr fun f h1 h2 => hab ((hA f h1).symm.trans (hB f h2))
  have c0 : ∀ f ∈ sssFaces D, (f.val ∩ DeepSites D).card = 0 := fun _ h => (Finset.mem_filter.mp h).2
  have c1 : ∀ f ∈ dssFaces D, (f.val ∩ DeepSites D).card = 1 := fun _ h => (Finset.mem_filter.mp h).2
  have c2 : ∀ f ∈ ddsFaces D, (f.val ∩ DeepSites D).card = 2 := fun _ h => (Finset.mem_filter.mp h).2
  have c3 : ∀ f ∈ dddFaces D, (f.val ∩ DeepSites D).card = 3 := fun _ h => (Finset.mem_filter.mp h).2
  rw [hEq,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hD 0 3 (by decide) _ _ c0 c3, hD 1 3 (by decide) _ _ c1 c3⟩,
         hD 2 3 (by decide) _ _ c2 c3⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hD 0 2 (by decide) _ _ c0 c2, hD 1 2 (by decide) _ _ c1 c2⟩),
      Finset.card_union_of_disjoint (hD 0 1 (by decide) _ _ c0 c1)]

/-- Under `e1 = 1, q0 = 0`, any face containing two distinct shell vertices lies in
`centralFaces D ∪ ssoFaces P`. -/
private theorem mem_central_or_sso_of_two_shell_e1 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    {f : D.Face} {s w : Fin D.m} (hs : s ∈ ShellSites D) (hw : w ∈ ShellSites D)
    (hne : s ≠ w) (hsf : s ∈ f.val) (hwf : w ∈ f.val) :
    f ∈ centralFaces D ∨ f ∈ ssoFaces (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) := by
  classical
  let P := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
  obtain ⟨kEar, hkEar, hOOO⟩ := singleEar_oooBoundaryEdges_eq_of_cover D hT he1 hq0
  let kPrev := boundaryPrev D kEar; let kNext := D.boundary.next kEar
  let earOOO : D.Face := boundaryEdgeFace D kEar
  have h7 := seven_le_boundary D
  have hPrevNe : kPrev ≠ kEar := fun h => by
    have hv := congrArg Fin.val (congrArg D.boundary.next h)
    have hnp : D.boundary.next kPrev = kEar := by
      unfold kPrev boundaryPrev; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D kEar
    rw [hnp] at hv; change kEar.val = (kEar.val + 1) % D.B at hv; have hl := kEar.isLt
    by_cases c1 : kEar.val + 1 < D.B
    · rw [Nat.mod_eq_of_lt c1] at hv; omega
    · rw [show kEar.val + 1 = D.B by omega, Nat.mod_self] at hv; omega
  have hPrevNextNe : kPrev ≠ kNext := fun h => by
    have hnp : D.boundary.next kPrev = kEar := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D kEar
    have := ownerStep_two_ne_next D kPrev
    have h2 : ownerStep D 2 kPrev = kNext := by
      apply Fin.ext; rw [ownerStep_val]; change _ = (kEar.val + 1) % D.B
      have := congrArg Fin.val hnp; change (kPrev.val + 1) % D.B = kEar.val at this
      rw [← this, Nat.mod_add_mod, Nat.add_assoc]
    have hv := congrArg Fin.val (h2.trans h.symm)
    rw [ownerStep_val] at hv; have hl := kPrev.isLt
    by_cases c1 : kPrev.val + 2 < D.B
    · rw [Nat.mod_eq_of_lt c1] at hv; omega
    · rw [show kPrev.val + 2 = (kPrev.val + 2 - D.B) + D.B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hEarP : D.boundary.owner kPrev ∈ earOOO.val := by
    have h := boundaryEdgeFace_mem_left D kPrev; rwa [hkEar.1] at h
  have hEarL : D.boundary.owner kEar ∈ earOOO.val := boundaryEdgeFace_mem_left D kEar
  have hEarR : D.boundary.owner kNext ∈ earOOO.val := boundaryEdgeFace_mem_right D kEar
  let e : Finset (Fin D.m) := {D.boundary.owner kPrev, D.boundary.owner kNext}
  have heEdge : e ∈ DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges D.center Finset.univ :=
    Finset.mem_filter.mpr
      ⟨(edgeOfAdjacent (adjacent_of_face D earOOO (D.owner_injective.ne hPrevNextNe) hEarP hEarR)).property,
       Finset.subset_univ _⟩
  have heNotBnd : e ∉ DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs D.center Finset.univ := by
    intro hb
    simp only [DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs,
      full_rim_eq_outer D.boundary D.normalizedCover D.rho_half,
      DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges,
      Finset.mem_image, Finset.mem_univ, true_and] at hb
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hb
    have hm1 : D.boundary.owner kPrev ∈ ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) :=
      hj ▸ by simp [e]
    have hm2 : D.boundary.owner kNext ∈ ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) :=
      hj ▸ by simp [e]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have hnp : D.boundary.next kPrev = kEar := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D kEar
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact hPrevNextNe ((D.owner_injective h1).trans (D.owner_injective h2).symm)
    · have hjP := D.owner_injective h1; have hjN := D.owner_injective h2
      have hne := ownerStep_two_ne_next D kPrev
      exact hne.1 (by
        rw [← hjP] at hjN; rw [← hjN]; apply Fin.ext; rw [ownerStep_val]
        have := congrArg Fin.val hnp; change (kPrev.val + 1) % D.B = kEar.val at this
        change (kEar.val + 1) % D.B = (kPrev.val + 2) % D.B
        rw [← this, Nat.mod_add_mod, Nat.add_assoc])
    · have hjP := D.owner_injective h1; have hjN := D.owner_injective h2
      have h3 : ownerStep D 3 kNext = kNext := by
        have hstep1 : D.boundary.next kNext = kPrev := by rw [hjN, ← hjP]
        rw [show (3 : ℕ) = 1 + (1 + 1) by rfl, ← ownerStep_add, ← ownerStep_add]
        have s1 : ownerStep D 1 kNext = kPrev := by
          apply Fin.ext; rw [ownerStep_val]; exact congrArg Fin.val hstep1
        have s2 : ownerStep D 1 kPrev = kEar := by
          apply Fin.ext; rw [ownerStep_val]; exact congrArg Fin.val hnp
        have s3 : ownerStep D 1 kEar = kNext := by
          apply Fin.ext; rw [ownerStep_val]; rfl
        rw [s1, s2, s3]
      have hv := congrArg Fin.val h3; rw [ownerStep_val] at hv; have hl := kNext.isLt
      by_cases c1 : kNext.val + 3 < D.B
      · rw [Nat.mod_eq_of_lt c1] at hv; omega
      · rw [show kNext.val + 3 = (kNext.val + 3 - D.B) + D.B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · exact hPrevNextNe ((D.owner_injective h1).trans (D.owner_injective h2).symm)
  have hInc := full_edge_incidence D.normalizedCover D.rho_half e heEdge
  simp only [heNotBnd, ↓reduceIte] at hInc
  have hEarIn : earOOO.val ∈ (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Finset.univ).filter (e ⊆ ·) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨earOOO.property, Finset.subset_univ _⟩, fun x hx => by
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx.elim (· ▸ hEarP) (· ▸ hEarR)⟩
  obtain ⟨fv, hfvM, hfvNe⟩ := Finset.exists_mem_ne (show 1 < ((DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Finset.univ).filter (e ⊆ ·)).card by omega) earOOO.val
  have hfvS := Finset.mem_filter.mp hfvM
  let chordSOO : D.Face := ⟨fv, (Finset.mem_filter.mp hfvS.1).1⟩
  have hchVal : chordSOO.val = fv := rfl
  have hchNeEar : chordSOO ≠ earOOO := fun h => hfvNe (hchVal.symm.trans (congrArg (·.val) h))
  have hchP : D.boundary.owner kPrev ∈ chordSOO.val := hchVal.symm ▸ hfvS.2 (by simp [e])
  have hchR : D.boundary.owner kNext ∈ chordSOO.val := hchVal.symm ▸ hfvS.2 (by simp [e])
  let nonEarIdx : Finset (Fin D.B) := ((Finset.univ : Finset (Fin D.B)).erase kEar).erase kPrev
  let nonEarSoo : Finset D.Face := nonEarIdx.image (boundaryEdgeFace D)
  have hBndPair (k : Fin D.B) (hk : k ∈ nonEarIdx) :
      (boundaryEdgeFace D k).val ∩ BoundarySites D = {D.boundary.owner k, D.boundary.owner (D.boundary.next k)} := by
    have hkN : k ∉ oooBoundaryEdges D := fun hm => by
      rw [hOOO] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim (Finset.mem_erase.mp hk).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hSh : boundaryEdgeApex D k ∈ ShellSites D := (boundaryEdgeApex_mem_boundary_or_shell D k).resolve_left fun hb =>
      hkN (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hb⟩)
    rw [boundaryEdgeFace_val D k]; ext u
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hb⟩
      rcases hm with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hb hSh).elim
    · rintro (rfl | rfl) <;> exact ⟨by simp, D.boundary.owner_boundary _⟩
  have hInjOn : Set.InjOn (boundaryEdgeFace D) ↑nonEarIdx := fun k1 hk1 k2 hk2 hEq => by
    have hpair : ({D.boundary.owner k1, D.boundary.owner (D.boundary.next k1)} : Finset _) =
        {D.boundary.owner k2, D.boundary.owner (D.boundary.next k2)} := by
      rw [← hBndPair k1 hk1, ← hBndPair k2 hk2, hEq]
    have hm1 : D.boundary.owner k1 ∈ ({D.boundary.owner k2, D.boundary.owner (D.boundary.next k2)} : Finset _) :=
      hpair ▸ by simp
    have hm2 : D.boundary.owner (D.boundary.next k1) ∈ ({D.boundary.owner k2, D.boundary.owner (D.boundary.next k2)} : Finset _) :=
      hpair ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1 | h1
    · exact D.owner_injective h1
    · rcases hm2 with h2 | h2
      · exfalso
        have hv := congrArg Fin.val ((D.owner_injective h1) ▸ D.owner_injective h2)
        change ((k2.val + 1) % D.B + 1) % D.B = k2.val at hv
        rw [Nat.mod_add_mod, Nat.add_assoc] at hv; have hl := k2.isLt
        by_cases c1 : k2.val + 2 < D.B
        · rw [Nat.mod_eq_of_lt c1] at hv; omega
        · rw [show k2.val + 2 = (k2.val + 2 - D.B) + D.B by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · exfalso
        have hk1 : k1 = D.boundary.next k2 := D.owner_injective h1
        have hk2 : D.boundary.next k1 = D.boundary.next k2 := D.owner_injective h2
        rw [hk1] at hk2
        have hv := congrArg Fin.val hk2
        change ((k2.val + 1) % D.B + 1) % D.B = (k2.val + 1) % D.B at hv
        set m := (k2.val + 1) % D.B; have hmLt : m < D.B := Nat.mod_lt _ D.boundary.count_pos
        by_cases c1 : m + 1 < D.B
        · rw [Nat.mod_eq_of_lt c1] at hv; omega
        · rw [show m + 1 = D.B by omega, Nat.mod_self] at hv; omega
  have hNonEarCard : nonEarSoo.card = D.B - 2 := by
    rw [Finset.card_image_of_injOn hInjOn]
    dsimp [nonEarIdx]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hPrevNe, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hEarNot : earOOO ∉ nonEarSoo := fun hm => by
    obtain ⟨k, hk, hke⟩ := Finset.mem_image.mp hm
    have hc : (earOOO.val ∩ BoundarySites D).card = 2 := by
      rw [← hke, hBndPair k hk, Finset.card_pair (D.owner_injective.ne fun h => by
        have hv := congrArg Fin.val h; change k.val = (k.val + 1) % D.B at hv; have hl := k.isLt
        by_cases c1 : k.val + 1 < D.B
        · rw [Nat.mod_eq_of_lt c1] at hv; omega
        · rw [show k.val + 1 = D.B by omega, Nat.mod_self] at hv; omega)]
    have h3 : 3 ≤ (earOOO.val ∩ BoundarySites D).card := by
      have : ({D.boundary.owner kPrev, D.boundary.owner kEar, D.boundary.owner kNext} : Finset _) ⊆
          earOOO.val ∩ BoundarySites D := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, D.boundary.owner_boundary _⟩
      have hEN : kEar ≠ kNext := fun h => by
        have hv := congrArg Fin.val h; change kEar.val = (kEar.val + 1) % D.B at hv; have hl := kEar.isLt
        by_cases c1 : kEar.val + 1 < D.B
        · rw [Nat.mod_eq_of_lt c1] at hv; omega
        · rw [show kEar.val + 1 = D.B by omega, Nat.mod_self] at hv; omega
      have hle := Finset.card_le_card this
      rwa [Finset.card_insert_of_notMem (by simp [D.owner_injective.ne hPrevNe, D.owner_injective.ne hPrevNextNe]),
           Finset.card_insert_of_notMem (by simp [D.owner_injective.ne hEN]), Finset.card_singleton] at hle
    omega
  have hChNot : chordSOO ∉ nonEarSoo := fun hm => by
    obtain ⟨k, hk, hke⟩ := Finset.mem_image.mp hm
    have hm1 : D.boundary.owner kPrev ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) :=
      hBndPair k hk ▸ hke ▸ Finset.mem_inter.mpr ⟨hchP, D.boundary.owner_boundary _⟩
    have hm2 : D.boundary.owner kNext ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) :=
      hBndPair k hk ▸ hke ▸ Finset.mem_inter.mpr ⟨hchR, D.boundary.owner_boundary _⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have hnp : D.boundary.next kPrev = kEar := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D kEar
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact hPrevNextNe ((D.owner_injective h1).trans (D.owner_injective h2).symm)
    · have hkp := D.owner_injective h1; have hkn := D.owner_injective h2
      have hne := ownerStep_two_ne_next D kPrev
      exact hne.1 (by
        rw [← hkp] at hkn; rw [← hkn]; apply Fin.ext; rw [ownerStep_val]
        have h1' := congrArg Fin.val hnp; change (kPrev.val + 1) % D.B = kEar.val at h1'
        change (kEar.val + 1) % D.B = (kPrev.val + 2) % D.B
        rw [← h1', Nat.mod_add_mod, Nat.add_assoc])
    · have hkp := D.owner_injective h1; have hkn := D.owner_injective h2
      have h3 : ownerStep D 3 kNext = kNext := by
        have hstep1 : D.boundary.next kNext = kPrev := by rw [hkn, ← hkp]
        rw [show (3 : ℕ) = 1 + (1 + 1) by rfl, ← ownerStep_add, ← ownerStep_add]
        have s1 : ownerStep D 1 kNext = kPrev := by apply Fin.ext; rw [ownerStep_val]; exact congrArg Fin.val hstep1
        have s2 : ownerStep D 1 kPrev = kEar := by apply Fin.ext; rw [ownerStep_val]; exact congrArg Fin.val hnp
        have s3 : ownerStep D 1 kEar = kNext := by apply Fin.ext; rw [ownerStep_val]; rfl
        rw [s1, s2, s3]
      have hv := congrArg Fin.val h3; rw [ownerStep_val] at hv; have hl := kNext.isLt
      by_cases c1 : kNext.val + 3 < D.B
      · rw [Nat.mod_eq_of_lt c1] at hv; omega
      · rw [show kNext.val + 3 = (kNext.val + 3 - D.B) + D.B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · exact hPrevNextNe ((D.owner_injective h1).trans (D.owner_injective h2).symm)
  let Outer : Finset D.Face := nonEarSoo ∪ {chordSOO, earOOO}
  have hOuterCard : Outer.card = D.B := by
    have hdisj : Disjoint nonEarSoo ({chordSOO, earOOO} : Finset D.Face) :=
      Finset.disjoint_left.mpr fun g hg hce => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hce
        exact hce.elim (fun h => hChNot (h ▸ hg)) (fun h => hEarNot (h ▸ hg))
    rw [Finset.card_union_of_disjoint hdisj, hNonEarCard, Finset.card_pair hchNeEar]; omega
  have hBndGe2 : ∀ g ∈ Outer, 2 ≤ (g.val ∩ BoundarySites D).card := fun g hg => by
    rcases Finset.mem_union.mp hg with h1 | h2
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1
      rw [hBndPair k hk, Finset.card_pair (D.owner_injective.ne fun h => by
        have hv := congrArg Fin.val h; change k.val = (k.val + 1) % D.B at hv; have hl := k.isLt
        by_cases c1 : k.val + 1 < D.B
        · rw [Nat.mod_eq_of_lt c1] at hv; omega
        · rw [show k.val + 1 = D.B by omega, Nat.mod_self] at hv; omega)]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · exact (Finset.card_pair (D.owner_injective.ne hPrevNextNe)).symm ▸ Finset.card_le_card fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          exact hx.elim (· ▸ Finset.mem_inter.mpr ⟨hchP, D.boundary.owner_boundary _⟩)
            (· ▸ Finset.mem_inter.mpr ⟨hchR, D.boundary.owner_boundary _⟩)
      · exact (Finset.card_pair (D.owner_injective.ne hPrevNextNe)).symm ▸ Finset.card_le_card fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          exact hx.elim (· ▸ Finset.mem_inter.mpr ⟨hEarP, D.boundary.owner_boundary _⟩)
            (· ▸ Finset.mem_inter.mpr ⟨hEarR, D.boundary.owner_boundary _⟩)
  have hBnd0 : ∀ g ∈ centralFaces D, (g.val ∩ BoundarySites D).card = 0 := fun g hg =>
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      (mem_interiorSites_iff D x).mp ((Finset.mem_filter.mp hg).2 (Finset.mem_inter.mp hx).1)
        (Finset.mem_inter.mp hx).2)
  have hBnd1 : ∀ g ∈ ssoFaces P, (g.val ∩ BoundarySites D).card = 1 := fun g hg => by
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hg
    have : (P.outsideFace idx).val ∩ BoundarySites D = {P.support idx} := by
      rw [P.outside_vertices idx]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hm, hb⟩
        rcases hm with rfl | rfl | rfl
        · exact ((mem_interiorSites_iff D _).mp (Finset.mem_inter.mp (P.vertex_mem idx)).1 hb).elim
        · exact ((mem_interiorSites_iff D _).mp (Finset.mem_inter.mp (P.vertex_mem _)).1 hb).elim
        · rfl
      · rintro rfl; exact ⟨by simp, P.support_outer idx⟩
    rw [this, Finset.card_singleton]
  have hUniv : centralFaces D ∪ ssoFaces P ∪ Outer = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_left.mpr fun g h1 h2 => by have := hBnd0 g h1; have := hBndGe2 g h2; omega,
             Finset.disjoint_left.mpr fun g h1 h2 => by have := hBnd1 g h1; have := hBndGe2 g h2; omega⟩),
          Finset.card_union_of_disjoint
            (Finset.disjoint_left.mpr fun g h1 h2 => by have := hBnd0 g h1; have := hBnd1 g h2; omega),
          hOuterCard, ssoFaces_card_eq P]
      have hCF := centralFaces_card_eq D hT (canonicalCoreCover D hT ha0) P
      have hFC := face_count D.boundary D.normalizedCover D.rho_half
      have hSD : D.m = D.B + shellCount D + deepCount D := site_decomposition D
      have hTot : (Finset.univ : Finset D.Face).card = D.faces.card := Fintype.card_coe D.faces
      change D.faces.card + D.B + 2 = 2 * D.m at hFC
      rw [hTot]; omega)
  have hfMem : f ∈ centralFaces D ∪ ssoFaces P ∪ Outer := hUniv ▸ Finset.mem_univ f
  rcases Finset.mem_union.mp hfMem with h12 | h3
  · exact Finset.mem_union.mp h12
  · exfalso
    have hGe2 := hBndGe2 f h3
    have hLe1 : (f.val ∩ BoundarySites D).card ≤ 1 := by
      have hSub : f.val ∩ BoundarySites D ⊆ f.val \ ({s, w} : Finset _) := fun x hx =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1, fun hm => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (Finset.mem_inter.mp hx).2 hs
          · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (Finset.mem_inter.mp hx).2 hw⟩
      have hc := Finset.card_le_card hSub
      rw [Finset.card_sdiff_of_subset (fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption), f.card, Finset.card_pair hne] at hc; omega
    omega

/-- **Unconditional `d = 3, c1 = c2 = 0, e1 = 1, q0 = 0` Profile Extraction** (for `md[78, 136]`). -/
theorem d3_excisedEar_hShell_mem_enumD3 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0)
    {K dMin dMax : Nat} (hK : shellCount D = K)
    (hDegBnd : ∀ z ∈ DeepSites D, dMin ≤ siteDegree D z ∧ siteDegree D z ≤ dMax) :
    ((dddFaces D).card = 0 ∧
      canonHShell (canonicalDihedralHShell D hT ha0 hK 0 false) ∈ enumD3F0Clean K dMin dMax) ∨
    ((dddFaces D).card = 1 ∧
      canonHShell (canonicalDihedralHShell D hT ha0 hK 0 false) ∈ enumD3F1Clean K dMin dMax) := by
  classical
  have hPureEmpty : pureShellSites D = ∅ := Finset.card_eq_zero.mp (by
    have h := pureShell_pocket_conservation_of_cover D hT hm30; omega)
  have hDSEq : deepShellSites D = ShellSites D := by
    ext s; exact ⟨fun hs => (Finset.mem_filter.mp hs).1, fun hs => by
      by_contra hN
      have hP : s ∈ pureShellSites D := Finset.mem_filter.mpr ⟨hs, fun v hv ha =>
        hN (Finset.mem_filter.mpr ⟨hs, v, hv, ha⟩)⟩
      rw [hPureEmpty] at hP; exact Finset.notMem_empty s hP⟩
  have hConn := deepGraphConnected_of_m30 D hT hm30
  have hBN := deepRingEdges_balanced_nonempty D hT hConn
  let C : SimpleCycle (deepRingEdges D) := Classical.choice (exists_simpleCycle hBN.1 hBN.2)
  have hCov := deepRingEdges_cycle_covers_all D hConn C
  have hImgDS : Finset.univ.image C.vertex = deepShellSites D := hCov.1
  have hCLen : C.length = K := by
    have := congrArg Finset.card hImgDS
    rw [Finset.card_image_of_injective _ C.vertex_injective, Finset.card_univ, Fintype.card_fin,
        hDSEq, ShellSites_card, hK] at this; exact this
  have hGe4 : 4 ≤ C.length := hCov.2
  have hDS (i : Fin C.length) : C.vertex i ∈ deepShellSites D := by
    rw [← hImgDS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hS (i : Fin C.length) : C.vertex i ∈ ShellSites D := (Finset.mem_filter.mp (hDS i)).1
  let st (i : Fin C.length) : DeepRingStarData D (C.vertex i) :=
    deepRingEdges_star_data D hConn (C.vertex i) (hDS i)
  have hNext (i : Fin C.length) : C.vertex (finRotate C.length i) = (st i).sNext := by
    have hm : (C.vertex i, C.vertex (finRotate C.length i)) ∈ outgoing (deepRingEdges D) (C.vertex i) :=
      Finset.mem_filter.mpr ⟨C.edge_mem i, rfl⟩
    rw [(st i).out_eq, Finset.mem_singleton] at hm; exact congrArg Prod.snd hm
  have hPrev (i : Fin C.length) : C.vertex ((finRotate C.length).symm i) = (st i).sPrev := by
    have hm : (C.vertex ((finRotate C.length).symm i), C.vertex i) ∈ incoming (deepRingEdges D) (C.vertex i) :=
      Finset.mem_filter.mpr ⟨by have := C.edge_mem ((finRotate C.length).symm i); rwa [Equiv.apply_symm_apply] at this, rfl⟩
    rw [(st i).in_eq, Finset.mem_singleton] at hm; exact congrArg Prod.fst hm
  have hVRL (i : Fin C.length) : (st i).vR = (st (finRotate C.length i)).vL := by
    have hEq := directed_edge_unique D.normalizedCover _ _ (C.vertex i, C.vertex (finRotate C.length i))
      (by rw [hNext i]; exact (st i).fOut_dir)
      (by have := (st (finRotate C.length i)).fIn_dir; rw [← hPrev, Equiv.symm_apply_apply] at this; exact this)
    have hV : ({(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} : Finset _) =
        {(st (finRotate C.length i)).vL, C.vertex i, C.vertex (finRotate C.length i)} := by
      have h1 := (st i).fOut_val; rw [← hNext i] at h1
      have h2 := (st (finRotate C.length i)).fIn_val
      have hP := hPrev (finRotate C.length i); rw [Equiv.symm_apply_apply] at hP; rw [← hP] at h2
      rw [← h1, ← h2, hEq]
    have hm : (st i).vR ∈ ({(st (finRotate C.length i)).vL, C.vertex i, C.vertex (finRotate C.length i)} : Finset _) :=
      hV ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact h
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hS i) (h ▸ (st i).vR_mem)).elim
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hS _) (h ▸ (st i).vR_mem)).elim
  have hFOutInj : Function.Injective (fun i : Fin C.length => (st i).fOut) := fun i j hij => by
    dsimp only at hij
    have hV : ({(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} : Finset _) =
        {(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} := by
      have h1 := (st i).fOut_val; rw [← hNext i] at h1
      have h2 := (st j).fOut_val; rw [← hNext j] at h2
      rw [← h1, ← h2, hij]
    have h1 : C.vertex i ∈ ({(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} : Finset _) := hV ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with hD | hEq | hSw
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hS i) (hD ▸ (st j).vR_mem)).elim
    · exact C.vertex_injective hEq
    · have h2 : C.vertex (finRotate C.length i) ∈ ({(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} : Finset _) :=
        hV ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with hD | hRev | hEqN
      · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hS _) (hD ▸ (st j).vR_mem)).elim
      · have hd1 : (C.vertex i, C.vertex (finRotate C.length i)) ∈ directedEdges (positiveTriangle (st i).fOut) := by
          rw [hNext i]; exact (st i).fOut_dir
        have hd2 : (C.vertex j, C.vertex (finRotate C.length j)) ∈ directedEdges (positiveTriangle (st i).fOut) := by
          rw [hij, hNext j]; exact (st j).fOut_dir
        rw [← hSw, ← hRev] at hd2
        exact (positive_no_reverse D.normalizedCover _ hd1 hd2).elim
      · have hv := congrArg Fin.val ((C.vertex_injective hSw).trans (C.vertex_injective hEqN).symm)
        rw [finRotate_val] at hv; have hl := i.isLt
        by_cases c1 : i.val + 1 < C.length
        · rw [Nat.mod_eq_of_lt c1] at hv; omega
        · rw [show i.val + 1 = C.length by omega, Nat.mod_self] at hv; omega
  have hKPos : 0 < K := by rw [← hCLen]; exact C.length_pos
  let P := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
  have hCentCard := centralFaces_card_eq D hT (canonicalCoreCover D hT ha0) P
  have hEulerD := (deep_edge_face_double_count D).2 (deep_euler_of_connected D hT hConn).1
  have hPartC := centralFaces_card_partition' D
  have hDssGeK : K ≤ (dssFaces D).card := by
    have hSub : Finset.univ.image (fun i : Fin C.length => (st i).fOut) ⊆ dssFaces D :=
      fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (st i).fOut_dss
    have hc := Finset.card_le_card hSub
    rw [Finset.card_image_of_injective _ hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen] at hc; exact hc
  have hSssEmpty : sssFaces D = ∅ := Finset.card_eq_zero.mp (by omega)
  have hDssEqImg : Finset.univ.image (fun i : Fin C.length => (st i).fOut) = dssFaces D :=
    Finset.eq_of_subset_of_card_le
      (fun f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (st i).fOut_dss)
      (by rw [Finset.card_image_of_injective _ hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen]; omega)
  have hDdsUniq : ∀ f ∈ ddsFaces D, ∃! i : Fin C.length, f ∈ (st i).ddsF := fun f hf => by
    have h2 : (f.val ∩ DeepSites D).card = 2 := (Finset.mem_filter.mp hf).2
    have hSubS : (f.val \ DeepSites D).card = 1 := by
      have := Finset.card_sdiff_add_card_inter f.val (DeepSites D); rw [f.card, h2] at this; omega
    obtain ⟨s, hsEq⟩ := Finset.card_eq_one.mp hSubS
    have hsM := Finset.mem_sdiff.mp (show s ∈ f.val \ DeepSites D by rw [hsEq]; simp)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by omega)
    have hzs : z ≠ s := fun h => hsM.2 (h ▸ (Finset.mem_inter.mp hz).2)
    have hadj := adjacent_of_face D f hzs (Finset.mem_inter.mp hz).1 hsM.1
    have hsS : s ∈ ShellSites D := (site_trichotomy D s).resolve_left
      (fun hb => not_adj_bnd_deep D (Finset.mem_inter.mp hz).2 hb hadj) |>.resolve_right hsM.2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hImgDS.symm ▸ hDSEq.symm ▸ hsS)
    refine ⟨i, ((st i).ddsF_iff f).mpr (Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ hsM.1⟩, hf⟩), fun j hj => ?_⟩
    have hMem : C.vertex j ∈ f.val \ DeepSites D := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp (((st j).ddsF_iff f).mp hj)).1).2,
       Finset.disjoint_left.mp (disjoint_shell_deep D) (hS j)⟩
    exact C.vertex_injective ((Finset.mem_singleton.mp (hsEq ▸ hMem)).trans hi.symm)
  have hSumDds : (∑ i : Fin C.length, (st i).ddsF.length) = (ddsFaces D).card := by
    have hEq : ddsFaces D = Finset.univ.biUnion (fun i : Fin C.length => (st i).ddsF.toFinset) := by
      ext f; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
      exact ⟨fun hf => let ⟨i, hi, _⟩ := hDdsUniq f hf; ⟨i, hi⟩,
             fun ⟨i, hi⟩ => (Finset.mem_inter.mp (((st i).ddsF_iff f).mp hi)).2⟩
    have hDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin C.length)))
        (fun i => (st i).ddsF.toFinset) := fun i _ j _ hij =>
      Finset.disjoint_left.mpr fun f h1 h2 =>
        hij ((hDdsUniq f (Finset.mem_inter.mp (((st i).ddsF_iff f).mp (List.mem_toFinset.mp h1))).2).unique
          (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2))
    rw [hEq, Finset.card_biUnion hDisj]
    exact Finset.sum_congr rfl fun i _ => (List.toFinset_card_of_nodup (st i).ddsF_nodup).symm
  obtain ⟨p0, L, hLLen, hLVal, hRes⟩ :=
    d3_cycle_step_profile D hT hm30 hd3 C hCLen hImgDS st hNext hPrev hVRL hSumDds hEulerD hDdsUniq hDegBnd
  have hSzP : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
  have hRimMatch (t : Fin K) :
      ∃ i : Fin C.length,
        shellRing P (t.cast hK.symm) = C.vertex i ∧
        shellRing P (Fin.cast hK.symm ⟨(t.val + 1) % K, Nat.mod_lt _ hKPos⟩) =
          C.vertex (finRotate C.length i) := by
    let idx := t.cast hSzP.symm; let f := P.insideFace idx
    have hfC : f ∈ centralFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset idx⟩
    have hfNot0 : (f.val ∩ DeepSites D).card ≠ 0 := fun h0 =>
      Finset.notMem_empty f (hSssEmpty ▸ Finset.mem_filter.mpr ⟨hfC, h0⟩)
    obtain ⟨_, _, hvf, hwf, hvw, _, _, _⟩ := directed_edge_owners D.normalizedCover f (P.inside_edge idx)
    have hvS : P.vertex idx ∈ ShellSites D := (Finset.mem_inter.mp (P.vertex_mem idx)).2
    have hwS : P.vertex (finRotate P.size idx) ∈ ShellSites D := (Finset.mem_inter.mp (P.vertex_mem _)).2
    have hCard1 : (f.val ∩ DeepSites D).card = 1 := by
      have hSub : f.val ∩ DeepSites D ⊆ f.val \ {P.vertex idx, P.vertex (finRotate P.size idx)} :=
        fun z hz => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun hm => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hvS (Finset.mem_inter.mp hz).2
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hwS (Finset.mem_inter.mp hz).2⟩
      have hLe := Finset.card_le_card hSub
      rw [Finset.card_sdiff_of_subset (fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption), f.card, Finset.card_pair hvw] at hLe; omega
    have hfDss : f ∈ dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCard1⟩
    rw [← hDssEqImg] at hfDss
    obtain ⟨i, _, hiEq⟩ := Finset.mem_image.mp hfDss
    have hFval : f.val = {(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} := by
      rw [← hiEq, (st i).fOut_val, ← hNext i]
    have hDirI : (C.vertex i, C.vertex (finRotate C.length i)) ∈ directedEdges (positiveTriangle f) := by
      rw [← hiEq, hNext i]; exact (st i).fOut_dir
    have hvEq : P.vertex idx = C.vertex i ∨ P.vertex idx = C.vertex (finRotate C.length i) := by
      have hm := hFval ▸ hvf; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hD | h1 | h2
      · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hvS (hD ▸ (st i).vR_mem)).elim
      · exact Or.inl h1
      · exact Or.inr h2
    have hwEq : P.vertex (finRotate P.size idx) = C.vertex i ∨
        P.vertex (finRotate P.size idx) = C.vertex (finRotate C.length i) := by
      have hm := hFval ▸ hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hD | h1 | h2
      · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hwS (hD ▸ (st i).vR_mem)).elim
      · exact Or.inl h1
      · exact Or.inr h2
    rcases hvEq with hv1 | hv2 <;> rcases hwEq with hw1 | hw2
    · exact absurd (hv1.trans hw1.symm) hvw
    · refine ⟨i, hv1, (by unfold shellRing; congr 1; apply Fin.ext; rw [finRotate_val]; dsimp [idx]; rw [hSzP] :
        shellRing P (Fin.cast hK.symm ⟨(t.val + 1) % K, Nat.mod_lt _ hKPos⟩) = P.vertex (finRotate P.size idx)).trans hw2⟩
    · have hE := P.inside_edge idx; rw [hv2, hw1] at hE
      exact (positive_no_reverse D.normalizedCover f hDirI hE).elim
    · exact absurd (hv2.trans hw2.symm) hvw
  obtain ⟨i0, hi0, _⟩ := hRimMatch ⟨0, hKPos⟩
  have hShiftAll (t : Fin K) :
      shellRing P (t.cast hK.symm) = C.vertex ⟨(i0.val + t.val) % C.length, Nat.mod_lt _ C.length_pos⟩ := by
    rcases t with ⟨t, ht⟩
    induction t with
    | zero => simpa [Nat.add_zero, Nat.mod_eq_of_lt i0.isLt] using hi0
    | succ m ih =>
      obtain ⟨j, hj1, hj2⟩ := hRimMatch ⟨m, by omega⟩
      have hjEq : j = ⟨(i0.val + m) % C.length, Nat.mod_lt _ C.length_pos⟩ :=
        C.vertex_injective (hj1.symm.trans (ih (by omega)))
      have hNextEq : finRotate C.length j = ⟨(i0.val + (m + 1)) % C.length, Nat.mod_lt _ C.length_pos⟩ := by
        apply Fin.ext; rw [finRotate_val, hjEq]; dsimp only
        rw [Nat.add_mod ((i0.val + m) % C.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hL : shellRing P ((⟨m + 1, ht⟩ : Fin K).cast hK.symm) =
          shellRing P (Fin.cast hK.symm ⟨(m + 1) % K, Nat.mod_lt _ hKPos⟩) := by
        unfold shellRing; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt ht]
      rw [hL, hj2, hNextEq]
  have hIntDeg (i : Fin C.length) : interiorNeighborCount D (C.vertex i) = 3 + (st i).ddsF.length := by
    have hSplit : interiorNeighborCount D (C.vertex i) =
        shellNeighborDegree D (C.vertex i) + deepDegree D (C.vertex i) := by
      unfold interiorNeighborCount shellNeighborDegree deepDegree
      have hU : neighbors D.center (C.vertex i) ∩ D.interiorSites =
          (neighbors D.center (C.vertex i) ∩ ShellSites D) ∪ (neighbors D.center (C.vertex i) ∩ DeepSites D) := by
        rw [← Finset.inter_union_distrib_left, shell_union_deep_eq_interior D]
      rw [hU, Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right (disjoint_shell_deep D)))]
    have hSub : ({(st i).sPrev, (st i).sNext} : Finset _) ⊆ neighbors D.center (C.vertex i) ∩ ShellSites D :=
      fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rw [← hPrev i]; obtain ⟨_, _, h1, h2, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fIn_dir
          rw [← hPrev i] at h1 hne; exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D _ hne.symm h2 h1), hS _⟩
        · rw [← hNext i]; obtain ⟨_, _, h1, h2, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fOut_dir
          rw [← hNext i] at h2 hne; exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D _ hne h1 h2), hS _⟩
    have hPN : (st i).sPrev ≠ (st i).sNext := by
      rw [← hPrev i, ← hNext i]; intro heq
      have hv := congrArg Fin.val (congrArg (finRotate C.length) (C.vertex_injective heq))
      rw [(finRotate C.length).apply_symm_apply, finRotate_val, finRotate_val, Nat.mod_add_mod] at hv
      have hl := i.isLt
      by_cases c1 : i.val + 2 < C.length
      · rw [Nat.mod_eq_of_lt c1] at hv; omega
      · rw [show i.val + 2 = (i.val + 2 - C.length) + C.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hRevSub : neighbors D.center (C.vertex i) ∩ ShellSites D ⊆ {(st i).sPrev, (st i).sNext} := fun w hw => by
      obtain ⟨hwN, hwS⟩ := Finset.mem_inter.mp hw; have hadj := mem_neighbors.mp hwN
      obtain ⟨f, h1, h2⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
      have htouch := (touch_iff f (edgeOfAdjacent hadj)).mpr ⟨h1, h2⟩
      have hif' : C.vertex i ∈ f.val := htouch (by simp [edgeOfAdjacent])
      have hwf' : w ∈ f.val := htouch (by simp [edgeOfAdjacent])
      rcases mem_central_or_sso_of_two_shell_e1 D hT ha0 he1 hq0 (hS i) hwS hadj.1 hif' hwf' with hfC | hfSSO
      · have h0 : (f.val ∩ DeepSites D).card ≠ 0 := fun hc =>
          Finset.notMem_empty f (hSssEmpty ▸ Finset.mem_filter.mpr ⟨hfC, hc⟩)
        have hCard1 : (f.val ∩ DeepSites D).card = 1 := by
          have hSubD : f.val ∩ DeepSites D ⊆ f.val \ {C.vertex i, w} := fun z hz =>
            Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun hm => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hS i) (Finset.mem_inter.mp hz).2
              · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hwS (Finset.mem_inter.mp hz).2⟩
          have hLe := Finset.card_le_card hSubD
          rw [Finset.card_sdiff_of_subset (fun x hx => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption), f.card, Finset.card_pair hadj.1] at hLe; omega
        have hfDss : f ∈ dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCard1⟩
        rw [← hDssEqImg] at hfDss
        obtain ⟨j, _, hjEq⟩ := Finset.mem_image.mp hfDss
        have hfVal : f.val = {(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} := by
          rw [← hjEq, (st j).fOut_val, ← hNext j]
        have hiJ := hfVal ▸ hif'; have hwJ := hfVal ▸ hwf'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hiJ hwJ
        rcases hiJ with hD | hij | hijN
        · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hS i) (hD ▸ (st j).vR_mem)).elim
        · rcases hwJ with hD | hw1 | hw2
          · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hwS (hD ▸ (st j).vR_mem)).elim
          · exact (hadj.1 (hij.trans hw1.symm)).elim
          · rw [C.vertex_injective hij.symm, hNext i] at hw2; simp [hw2]
        · rcases hwJ with hD | hw1 | hw2
          · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hwS (hD ▸ (st j).vR_mem)).elim
          · have hjP : j = (finRotate C.length).symm i :=
              (finRotate C.length).injective (by rw [(finRotate C.length).apply_symm_apply]; exact C.vertex_injective hijN.symm)
            rw [hjP, hPrev i] at hw1; simp [hw1]
          · exact (hadj.1 (hijN.trans hw2.symm)).elim
      · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hfSSO
        let t : Fin K := idx.cast hSzP
        obtain ⟨j, hj1, hj2⟩ := hRimMatch t
        have hP1 : P.vertex idx = C.vertex j := hj1
        have hP2 : P.vertex (finRotate P.size idx) = C.vertex (finRotate C.length j) := by
          have : shellRing P (Fin.cast hK.symm ⟨(t.val + 1) % K, Nat.mod_lt _ hKPos⟩) =
              P.vertex (finRotate P.size idx) := by
            unfold shellRing; congr 1; apply Fin.ext; rw [finRotate_val]
            exact congrArg (fun m => (idx.val + 1) % m) hSzP.symm
          exact this.symm.trans hj2
        have hOv := P.outside_vertices idx; rw [hP1, hP2] at hOv
        rw [hOv] at hif' hwf'; simp only [Finset.mem_insert, Finset.mem_singleton] at hif' hwf'
        rcases hif' with hi1 | hi2 | hiB
        · rcases hwf' with hw1 | hw2 | hwB
          · exact (hadj.1 (hi1.trans hw1.symm)).elim
          · rw [C.vertex_injective hi1.symm, hNext i] at hw2; simp [hw2]
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hwB ▸ P.support_outer idx) hwS).elim
        · rcases hwf' with hw1 | hw2 | hwB
          · have hjP : j = (finRotate C.length).symm i :=
              (finRotate C.length).injective (by rw [(finRotate C.length).apply_symm_apply]; exact C.vertex_injective hi2.symm)
            rw [hjP, hPrev i] at hw1; simp [hw1]
          · exact (hadj.1 (hi2.trans hw2.symm)).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hwB ▸ P.support_outer idx) hwS).elim
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (hiB ▸ P.support_outer idx) (hS i)).elim
    have hSh2 : shellNeighborDegree D (C.vertex i) = 2 := by
      unfold shellNeighborDegree; rw [Finset.eq_of_subset_of_card_le hRevSub (Finset.card_le_card hSub), Finset.card_pair hPN]
    have := (st i).ddsLen_eq; omega
  have hCanonEq : canonHShell (canonicalDihedralHShell D hT ha0 hK 0 false) = canonHShell L.toArray := by
    have hSz1 : (canonicalDihedralHShell D hT ha0 hK 0 false).size = K := by
      simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
    have hSz2 : L.toArray.size = K := by simpa using hLLen
    have hEq : checkHShellDihedralEq (canonicalDihedralHShell D hT ha0 hK 0 false) L.toArray
        ((i0.val + K - p0 % K) % K) false = true :=
      checkHShellDihedralEq_iff.mpr ⟨hSz1.trans hSz2.symm, by omega, fun j hj => by
        rw [hSz2] at hj; simp only [Bool.false_eq_true, ↓reduceIte, hSz2]
        rw [canonicalDihedralHShell_getD D hT ha0 hK 0 false hj]
        have hR : L.toArray.getD (((i0.val + K - p0 % K) % K + j) % K) 0 =
            L.getD (((i0.val + K - p0 % K) % K + j) % K) 0 := by
          simp [Array.getD, List.getD, hLLen, Nat.mod_lt _ hKPos]
        rw [hR, ← hLVal _ (Nat.mod_lt _ hKPos)]
        have hIdxEq : (⟨(p0 + ((i0.val + K - p0 % K) % K + j) % K) % C.length, Nat.mod_lt _ C.length_pos⟩ : Fin C.length) =
            ⟨(i0.val + j) % C.length, Nat.mod_lt _ C.length_pos⟩ := by
          apply Fin.ext; simp only [hCLen]
          have hpLt : p0 % K < K := Nat.mod_lt _ hKPos
          have hdm := Nat.div_add_mod p0 K; rw [Nat.mul_comm] at hdm
          rw [Nat.add_mod p0 (((i0.val + K - p0 % K) % K + j) % K) K, Nat.mod_mod, ← Nat.add_mod,
              show p0 + ((i0.val + K - p0 % K) % K + j) = (i0.val + K - p0 % K) % K + (p0 + j) by omega,
              Nat.mod_add_mod, show (i0.val + K - p0 % K) + (p0 + j) = (i0.val + j) + (p0 / K + 1) * K by
                rw [Nat.add_mul, Nat.one_mul]; omega, Nat.add_mul_mod_self_right]
        rw [hIdxEq]
        have hSr : DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing D hT ha0 hK 0 false ⟨j, hj⟩ =
            C.vertex ⟨(i0.val + j) % C.length, Nat.mod_lt _ C.length_pos⟩ := by
          refine (congrArg (shellRing P) (Fin.ext (by simp [dihedralShellIdx, Nat.mod_eq_of_lt hj]))).trans (hShiftAll ⟨j, hj⟩)
        rw [hSr]
        exact hIntDeg _⟩
    exact canonHShell_eq_of_dihedral (by omega) (by omega) hEq
  exact hRes.imp (fun ⟨hf, hm⟩ => ⟨hf, hCanonEq.symm ▸ hm⟩) (fun ⟨hf, hm⟩ => ⟨hf, hCanonEq.symm ▸ hm⟩)

/-- **Unconditional `md[78]` `f = 0` `hFind` (`si ∈ [15, 25]`)**: `dMax = 8` is unconditional. -/
theorem md78_f0_hFind_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hB17 : D.B = 17) (hK10 : shellCount D = 10) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0) (hF0 : (dddFaces D).card = 0) :
    ∃ (si : Nat) (hSiLt : si < cyclicDPAllPayloads.size) (data : Array Int)
      (_ : (cyclicDPAllPayloads[si]'hSiLt).decode = some data) (cert : K301FullCert)
      (_ : decodeK301FullCert data = some cert) (skIdx skShift : Nat) (mirror : Bool),
      si ∈ [15, 25] ∧
      findSkelIdxByHShellDihedral cert.skels (canonicalDihedralHShell D hT ha0 hK10 0 false) =
        some (skIdx, skShift, mirror) := by
  have hCap := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.1 hB17 he1
  have hM := d3_excisedEar_hShell_mem_enumD3 (dMin := 4) (dMax := 8) D hT ha0 hm30 hd3 hc1 hc2 he1 hq0 hK10
    (fun z hz => ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), hCap z hz⟩)
  exact DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.md78_f0_hFind_of_profile
    (by simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell])
    (hM.resolve_right (fun h => by omega)).2

/-- **Unconditional `md[78]` `f = 1` `hFind` (`si ∈ [26, 16]`)**: `dMax = 8` is unconditional. -/
theorem md78_f1_hFind_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hB17 : D.B = 17) (hK10 : shellCount D = 10) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0) (hF1 : (dddFaces D).card = 1) :
    ∃ (si : Nat) (hSiLt : si < cyclicDPAllPayloads.size) (data : Array Int)
      (_ : (cyclicDPAllPayloads[si]'hSiLt).decode = some data) (cert : K301FullCert)
      (_ : decodeK301FullCert data = some cert) (skIdx skShift : Nat) (mirror : Bool),
      si ∈ [26, 16] ∧
      findSkelIdxByHShellDihedral cert.skels (canonicalDihedralHShell D hT ha0 hK10 0 false) =
        some (skIdx, skShift, mirror) := by
  have hCap := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.1 hB17 he1
  have hM := d3_excisedEar_hShell_mem_enumD3 (dMin := 4) (dMax := 8) D hT ha0 hm30 hd3 hc1 hc2 he1 hq0 hK10
    (fun z hz => ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), hCap z hz⟩)
  exact DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.md78_f1_hFind_of_profile
    (by simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell])
    (hM.resolve_left (fun h => by omega)).2

/-- **Unconditional `md[136]` `f = 1` `hFind` (`si ∈ [27]`)**: `dMax = 8` is unconditional. -/
theorem md136_hFind_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hB18 : D.B = 18) (hK9 : shellCount D = 9) (hd3 : deepCount D = 3)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 1) (hq0 : quadCapCount D = 0) (hF1 : (dddFaces D).card = 1) :
    ∃ (si : Nat) (hSiLt : si < cyclicDPAllPayloads.size) (data : Array Int)
      (_ : (cyclicDPAllPayloads[si]'hSiLt).decode = some data) (cert : K301FullCert)
      (_ : decodeK301FullCert data = some cert) (skIdx skShift : Nat) (mirror : Bool),
      si ∈ [27] ∧
      findSkelIdxByHShellDihedral cert.skels (canonicalDihedralHShell D hT ha0 hK9 0 false) =
        some (skIdx, skShift, mirror) := by
  have hCap := (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.2.2.2.2 hB18 hq0 he1
  have hM := d3_excisedEar_hShell_mem_enumD3 (dMin := 4) (dMax := 8) D hT ha0 hm30 hd3 hc1 hc2 he1 hq0 hK9
    (fun z hz => ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), hCap z hz⟩)
  exact DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.md136_hFind_of_profile
    (by simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell])
    (hM.resolve_left (fun h => by omega)).2

/-! #### Exact `extra = 0` Sub-Catalog Checks for `md[21, 22, 68, 69, 79]` -/

/-- Exact canonical `hShell` list exported by a list of `CyclicDP` shard indices. -/
def cyclicDPCanonHShells (sis : List Nat) : List (List Nat) :=
  (sis.flatMap fun si =>
    match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
    | none => []
    | some c => c.skels.toList.map fun sk => canonHShell sk.hShell).eraseDups

theorem cyclicDP_self_covers_ok (sis : List Nat) :
    checkCyclicDPGroupCoversCanonList sis (cyclicDPCanonHShells sis) = true := by
  unfold checkCyclicDPGroupCoversCanonList cyclicDPCanonHShells
  exact List.all_eq_true.mpr fun ch hch => List.contains_iff_mem.mpr (List.mem_eraseDups.mp hch)

theorem md21_f0_catalog_sub_2ear_ok :
    (cyclicDPCanonHShells [24]).all (fun h =>
      (addOneEarHShell (addOneEarHShell (enumD3F0Clean 9 4 7))).contains h) = true := by native_decide

theorem md21_f1_catalog_sub_2ear_ok :
    (cyclicDPCanonHShells [39, 4]).all (fun h =>
      (addOneEarHShell (addOneEarHShell (enumD3F1Clean 9 4 7))).contains h) = true := by native_decide

theorem md68_f1_catalog_sub_2ear_ok :
    (cyclicDPCanonHShells [40, 32]).all (fun h =>
      (addOneEarHShell (addOneEarHShell (enumD3F1Clean 8 4 7))).contains h) = true := by native_decide

theorem md22_catalog_sub_clean9_ok :
    (cyclicDPCanonHShells [41, 28]).all (fun h =>
      (enumD3F0Clean 9 4 8 ++ enumD3F1Clean 9 4 8).contains h) = true := by native_decide

theorem md69_catalog_sub_clean8_ok :
    (cyclicDPCanonHShells [5, 6, 17]).all (fun h =>
      (enumD3F0Clean 8 4 8 ++ enumD3F1Clean 8 4 8).contains h) = true := by native_decide

theorem md79_catalog_sub_1ear_ok :
    (cyclicDPCanonHShells [7]).all (fun h =>
      (addOneEarHShell (enumD3F1Clean 9 5 8)).contains h) = true := by native_decide

/-- Generic peel-parameterized `hFind` for any `CyclicDP` shard subset `sis`
(`md[21, 22, 68, 69, 79]`, whose complements are discharged by `FlowDuality` K4 peels). -/
theorem cyclicDPFind_of_in_peel_catalog (sis : List Nat) {hPhys : Array Nat}
    (hPos : 0 < hPhys.size) (hInCat : canonHShell hPhys ∈ cyclicDPCanonHShells sis) :
    ∃ (si : Nat) (hSiLt : si < cyclicDPAllPayloads.size) (data : Array Int)
      (_ : (cyclicDPAllPayloads[si]'hSiLt).decode = some data) (cert : K301FullCert)
      (_ : decodeK301FullCert data = some cert) (skIdx skShift : Nat) (mirror : Bool),
      si ∈ sis ∧ findSkelIdxByHShellDihedral cert.skels hPhys = some (skIdx, skShift, mirror) :=
  cyclicDPFind_of_canon_mem (cyclicDP_self_covers_ok sis) hPos hInCat

/-- Unconditional pure-geometry deep-degree caps for `md[20]` (`B = 16, e1 = 0`) and
`md[67]` (`B = 17, e1 = 0`): both yield `siteDegree ≤ 9` purely from
`deep_star_deg_cap_unconditional_of_cover`. Tighter caps (`≤ 7`, `[5,8]`, `≤ 8`) come from
`FlowDuality` K4 peels (`flowDuality 6, 0, 7, 1`). -/
theorem md20_md67_deg_caps_pure (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (he1 : singleEarCount D = 0) :
    (D.B = 16 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 9) ∧
    (D.B = 17 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 9) :=
  ⟨fun hB => (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.1 hB he1,
   fun hB => (deep_star_deg_cap_unconditional_of_cover D hT hm30).2.2.2.1 hB he1⟩

end

end DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonBijection
