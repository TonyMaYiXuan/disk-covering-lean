module

public import DiskCovering.N30.Lower.Residual.PartitionTree.HigherDCatalog
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.HigherDCatalog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! Higher-`d` (`d=4,5`) clean bridge closing `md[25,28,70]` (`6/6`) and all `8/10` non-ear `k3Tree` cells (`15/20`) unconditionally.
Bypasses `d5Specs 1` typo on `[0,1,0,2,3,4,2]` via `d5F1CFixedHShells`; certifies `pi58CanonList_covers_enumD4F2_56`
(`PartitionTree.HigherDCatalog.md26_f2_pi58_mem` omits `gCore=3 ∨ gTip=3` and `5 ≤ siteDegree ≤ 6`).
Ear cells `md[26,71]` are deferred so this file stays `<= 140 KiB`. -/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.HigherDBridge

open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges directed_edge_unique directed_edge_owners
   positiveTriangle_valid positiveTriangle_vertices directed_or_swap_iff)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
  (Edge edgeOfAdjacent faceBoundary touch)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
  (touching_faces_card_le_two edgeCoefficient edgeCoefficient_eq_filter)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (SimpleCycle finRotate_val)
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence (positive_no_reverse)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition hiding dddFaces
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
open DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables
open DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter
open DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
open DiskCovering.N30.Lower.Residual.PartitionTree.HigherDCatalog
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative (decodePartitionTreeBundleFromPayload)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount adjacent_of_face interior_degree_ge_four interior_edge_second_face_of_mem)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites BoundarySites incidentFaces siteDegree deepDegree
   shellNeighborDegree deepShellSites pureShellSites singlePocketCount doublePocketCount
   singleEarCount quadCapCount attachedLeafCount
   disjoint_shell_deep disjoint_boundary_shell disjoint_boundary_deep
   DeepSites_subset_interior DeepSites_card deep_site_degree_split)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (dddFaces ddsFaces mem_dddFaces_iff)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (deepDdsCount deepDddCount deepBranchCount deep_dss_run_n2_n3_on_cover
   deepVoronoiEdges deep_edge_face_double_count dddFaces_card_eq_dddFaceCount)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (deep_euler_of_connected deepRingEdges DeepRingStarData deepRingEdges_cycle_covers_all)
open DiskCovering.N30.Lower.Residual.OneDeep.PocketDecomposition
  (interior_cycle_filling_no_untouched_shell)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward (extractCentralPatchData shellRing)
open DiskCovering.N30.Lower.Residual.Frontend.Realization (unconditional_b16_no_adjacent_deg4_deep)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (deep_star_deg_cap_unconditional_of_cover pureShell_pocket_conservation_of_cover)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction (domainPoint_mem_props)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (attachedLeafCount_zero_of_domainBox oooBoundaryEdges_empty_of_counts_zero)

open Finset (mem_univ mem_inter mem_sdiff mem_biUnion mem_image mem_insert mem_erase
  mem_powersetCard mem_offDiag card_le_card card_bij eq_of_subset_of_card_le
  card_pair card_erase_of_mem card_singleton disjoint_left mem_toList nodup_toList length_toList
  card_insert_of_notMem inter_subset_left inter_subset_right card_sdiff_of_subset)
open List (getElem_mem getElem_map getElem_range mem_range mem_map mem_flatMap mem_cons mem_append
  contains_iff_mem all_eq_true any_eq_true nodup_range length_map length_range mem_toFinset
  toFinset_card_of_nodup mem_eraseDups)
open Nat (mod_lt mod_eq_of_lt add_mod_right add_mod_mod mod_add_mod)

private abbrev RVC := RadialStrictVoronoiCover 30 radius
private noncomputable abbrev cHS := DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell

@[expose] public section

def d5F1CFixedHShells : List (List Nat) :=
  enumWalkHShells 5 [0,1,0,2,3,4,2] [2,1,3,2,2] [(0,1),(0,2),(2,3),(2,4),(3,4)] 9 4 9 true false
def refD5Clean9 : List (List Nat) := enumD5Clean 9 4 9 true
theorem d5_f1_c_fixed_subset_enumD5Clean : d5F1CFixedHShells.all (fun x => refD5Clean9.contains x) = true := by native_decide
theorem pi58CanonList_covers_enumD4F2_56 :
    (addOneEarHShell (enumD4ByF 2 9 5 6 false false)).all (fun x => pi58CanonList.contains x) = true := by native_decide

private lemma getD0 {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 = xs[i]'hi := by simp [List.getD, hi]
private lemma cyc_shift {K a b : Nat} (ha : a < K) (hb : b < K) : (a + (b + K - a) % K) % K = b := by
  rw [add_mod_mod, show a + (b + K - a) = b + K by omega, add_mod_right, mod_eq_of_lt hb]
private lemma cyc_shift_mod {K a b : Nat} (hb : b < K) : (a + (b + K - a % K) % K) % K = b := by
  have := mod_lt a (by omega : 0 < K)
  rw [add_mod_mod, ← mod_add_mod a, show a % K + (b + K - a % K) = b + K by omega, add_mod_right, mod_eq_of_lt hb]
private lemma mod_pred_succ {K x : Nat} (hx : x < K) : ((x + K - 1) % K + 1) % K = x := by
  rw [mod_add_mod, show x + K - 1 + 1 = x + K by omega, add_mod_right, mod_eq_of_lt hx]
private lemma mod_succ_pred {K x : Nat} (hx : x < K) : ((x + 1) % K + K - 1) % K = x := by
  rw [show (x + 1) % K + K - 1 = (x + 1) % K + (K - 1) by omega, mod_add_mod,
      show x + 1 + (K - 1) = x + K by omega, add_mod_right, mod_eq_of_lt hx]
private lemma mod_add_cancel' {K p x y : Nat} (hx : x < K) (hy : y < K) (h : (p + x) % K = (p + y) % K) : x = y := by
  set pm := p % K; have hpm : pm < K := mod_lt p (by omega)
  have h1 : (pm + x) % K = (pm + y) % K := by change (p % K + x) % K = (p % K + y) % K; rw [mod_add_mod, mod_add_mod]; exact h
  have h2 (z) (hz : z < K) : (pm + z) % K = if pm + z < K then pm + z else pm + z - K := by
    by_cases c : pm + z < K
    · rw [ite_eq_left c, mod_eq_of_lt c]
    · rw [ite_eq_right c]; exact (congrArg (· % K) (show pm + z = (pm + z - K) + K by omega)).trans (by rw [add_mod_right, mod_eq_of_lt (by omega)])
  rw [h2 x hx, h2 y hy] at h1; split_ifs at h1 <;> omega

private lemma list_count_eq_filter (xs : List Nat) (v : Nat) :
    xs.count v = ((List.range xs.length).filter fun i => xs.getD i 0 == v).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.count_cons, List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    simp only [List.getD_cons_zero, ih]; split_ifs <;> simp_all [Function.comp_def, Nat.add_comm]

private lemma mem_compositions : ∀ (k rem : Nat) (g : List Nat), 1 ≤ k → g.length = k → g.sum = rem → g ∈ compositions k rem
  | 0, _, _, hk, _, _ => by omega
  | 1, _, [x], _, _, hS => by simp at hS; subst hS; simp [compositions]
  | 1, _, [], _, hL, _ => by simp at hL
  | 1, _, _::_::_, _, hL, _ => by simp at hL
  | k+2, rem, x::xs, _, hL, hS => mem_flatMap.mpr ⟨x, mem_range.mpr (by simp at hS; omega),
      mem_map.mpr ⟨xs, mem_compositions (k+1) (rem-x) xs (by omega) (by simp at hL; omega) (by simp at hS; omega), rfl⟩⟩
  | _+2, _, [], _, hL, _ => by simp at hL

private theorem canonHShell_eq_of_rot {a : Array Nat} {L : List Nat} (haPos : 0 < a.size) (hLen : L.length = a.size)
    (hSh : ∃ s < a.size, ∀ j < a.size, a.getD j 0 = L.getD ((s + j) % a.size) 0) :
    canonHShell a = canonHShell L.toArray := by
  obtain ⟨s, _, hPt⟩ := hSh
  exact canonHShell_eq_of_dihedral haPos (by simp [hLen, haPos]) (s := s) (m := false)
    (checkHShellDihedralEq_iff.mpr ⟨by simp [hLen], by simp [hLen, haPos], fun j hj => by
      have hja : j < a.size := by simpa [hLen] using hj
      have hLt : (s + j) % a.size < L.length := by rw [hLen]; exact mod_lt _ haPos
      simp only [List.size_toArray, hLen, hPt j hja]
      change L.getD ((s + j) % a.size) 0 = L.toArray.getD ((s + j) % a.size) 0
      simp [Array.getD, List.getD, hLt]⟩)

private lemma getElem_set!_eq (arr : Array Nat) (idx val t : Nat) (ht : t < arr.size) :
    (arr.set! idx val)[t]'(by simpa using ht) = if t = idx then val else arr[t]'ht := by
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds]
  by_cases hc : idx < arr.size
  · simp only [hc, ↓reduceDIte, Array.getElem_set]; by_cases h : t = idx <;> simp [h, Ne.symm]
  · simp only [hc, ↓reduceDIte]; rw [ite_eq_right (by omega)]

private lemma flatMap_finRange_lex {n : Nat} {β : Type} (len : Fin n → Nat) (mk : ∀ i : Fin n, Fin (len i) → β)
    (key : β → Nat × Nat) (hkey : ∀ i r, key (mk i r) = (i.val, r.val)) :
    let xs := (List.finRange n).flatMap fun i => (List.finRange (len i)).map (mk i)
    (∀ t1 t2 (h1 : t1 < xs.length) (h2 : t2 < xs.length), t1 < t2 →
      (key (xs[t1]'h1)).1 < (key (xs[t2]'h2)).1 ∨ ((key (xs[t1]'h1)).1 = (key (xs[t2]'h2)).1 ∧ (key (xs[t1]'h1)).2 < (key (xs[t2]'h2)).2)) ∧
    (∀ i r, ∃ t, ∃ (ht : t < xs.length), xs[t]'ht = mk i r) := by
  have hAux : ∀ (is : List (Fin n)), is.Pairwise (·.val < ·.val) →
      let ys := is.flatMap fun i => (List.finRange (len i)).map (mk i)
      (∀ t1 t2 (h1 : t1 < ys.length) (h2 : t2 < ys.length), t1 < t2 →
        (key (ys[t1]'h1)).1 < (key (ys[t2]'h2)).1 ∨ ((key (ys[t1]'h1)).1 = (key (ys[t2]'h2)).1 ∧ (key (ys[t1]'h1)).2 < (key (ys[t2]'h2)).2)) ∧
      (∀ i ∈ is, ∀ r, ∃ t, ∃ (ht : t < ys.length), ys[t]'ht = mk i r) := by
    intro is; induction is with
    | nil => intro _; exact ⟨fun _ _ h1 => by simp at h1, fun _ h => by simp at h⟩
    | cons a rest ih =>
      intro hPw; have ⟨hH, hT⟩ := List.pairwise_cons.mp hPw; have ⟨iL, iC⟩ := ih hT
      set B := (List.finRange (len a)).map (mk a); set R := rest.flatMap fun i => (List.finRange (len i)).map (mk i)
      have hKB (i) (hi : i < B.length) : key (B[i]'hi) = (a.val, i) := by
        change key (((List.finRange (len a)).map (mk a))[i]'hi) = (a.val, i); rw [getElem_map, List.getElem_finRange, hkey]; rfl
      refine ⟨fun t1 t2 h1 h2 h12 => ?_, fun i hi r => ?_⟩
      · have hCons : (a :: rest).flatMap (fun i => (List.finRange (len i)).map (mk i)) = B ++ R := List.flatMap_cons
        simp only [hCons] at h1 h2 ⊢; by_cases c1 : t1 < B.length
        · by_cases c2 : t2 < B.length
          · right; rw [List.getElem_append_left c1, List.getElem_append_left c2, hKB t1 c1, hKB t2 c2]; exact ⟨rfl, h12⟩
          · left; have hT2 : t2 - B.length < R.length := by rw [List.length_append] at h2; omega
            rw [List.getElem_append_left c1, List.getElem_append_right (Nat.le_of_not_lt c2), hKB t1 c1]
            obtain ⟨b, hb, hbm⟩ := mem_flatMap.mp (getElem_mem hT2); obtain ⟨rb, _, hrb⟩ := mem_map.mp hbm
            rw [← hrb, hkey]; exact hH b hb
        · have hT1 : t1 - B.length < R.length := by rw [List.length_append] at h1; omega
          have hT2 : t2 - B.length < R.length := by rw [List.length_append] at h2; omega
          rw [List.getElem_append_right (Nat.le_of_not_lt c1), List.getElem_append_right (by omega)]
          exact iL (t1 - B.length) (t2 - B.length) hT1 hT2 (by omega)
      · rcases mem_cons.mp hi with rfl | hR
        · have hRL : r.val < ((List.finRange (len i)).map (mk i)).length := by simp [r.isLt]
          refine ⟨r.val, by rw [List.flatMap_cons, List.length_append]; omega, ?_⟩
          have hE : ((i :: rest).flatMap fun x => (List.finRange (len x)).map (mk x)) =
              ((List.finRange (len i)).map (mk i)) ++ (rest.flatMap fun x => (List.finRange (len x)).map (mk x)) := List.flatMap_cons
          simp only [hE, List.getElem_append_left hRL, getElem_map, List.getElem_finRange]
          exact congrArg (mk i) (Fin.ext rfl)
        · obtain ⟨t, ht, htE⟩ := iC i hR r
          refine ⟨B.length + t, by rw [List.flatMap_cons, List.length_append]; exact Nat.add_lt_add_left ht _, ?_⟩
          have hE : ((a :: rest).flatMap fun x => (List.finRange (len x)).map (mk x)) = B ++ R := List.flatMap_cons
          simp only [hE, List.getElem_append_right (Nat.le_add_right B.length t), Nat.add_sub_cancel_left, htE]
  have ⟨h1, h2⟩ := hAux (List.finRange n) (List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simpa using h)
  exact ⟨h1, fun i r => h2 i (List.mem_finRange i) r⟩

private structure RingData (D : RVC) where
  C : SimpleCycle (deepRingEdges D)
  st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)
  hImgDS : Finset.univ.image C.vertex = deepShellSites D
  hGe4 : 4 ≤ C.length
  hS : ∀ i : Fin C.length, C.vertex i ∈ ShellSites D
  hNext : ∀ i : Fin C.length, C.vertex (finRotate C.length i) = (st i).sNext
  hPrev : ∀ i : Fin C.length, C.vertex ((finRotate C.length).symm i) = (st i).sPrev
  hFOutEq : ∀ i : Fin C.length, (st i).fOut = (st (finRotate C.length i)).fIn
  hVRL : ∀ i : Fin C.length, (st i).vR = (st (finRotate C.length i)).vL
  hDdsUniq : ∀ f ∈ ddsFaces D, ∃! i : Fin C.length, f ∈ (st i).ddsF
  hSumDds : (∑ i : Fin C.length, (st i).ddsF.length) = (ddsFaces D).card
  hEulerD : (ddsFaces D).card + (dddFaces D).card + 2 = 2 * deepCount D

private abbrev RingData.fin {D : RVC} (dr : RingData D) (o : Nat) : Fin dr.C.length := ⟨(0 + o) % dr.C.length, mod_lt _ dr.C.length_pos⟩
private abbrev RingData.stAt {D : RVC} (dr : RingData D) (o : Nat) := dr.st (dr.fin o)
private lemma RingData.fin_lt {D : RVC} (dr : RingData D) {a : Nat} (ha : a < dr.C.length) : dr.fin a = ⟨a, ha⟩ := Fin.ext (by simp [mod_eq_of_lt ha])
private lemma RingData.fin_eq {D : RVC} (dr : RingData D) {a b : Nat} (h : a % dr.C.length = b % dr.C.length) : dr.fin a = dr.fin b := Fin.ext (by simpa [RingData.fin] using h)
private lemma st_val {D : RVC} (dr : RingData D) {i j : Fin dr.C.length} (h : i = j) {α} (f : ∀ k, DeepRingStarData D (dr.C.vertex k) → α) : f i (dr.st i) = f j (dr.st j) := by subst h; rfl
private lemma st_iff {D : RVC} (dr : RingData D) {i j : Fin dr.C.length} (h : i = j) (P : ∀ k, DeepRingStarData D (dr.C.vertex k) → Prop) : P i (dr.st i) ↔ P j (dr.st j) := by subst h; rfl

private lemma zero_chain_vRL {D : RVC} (dr : RingData D) (a k : Nat)
    (hZ : ∀ j, 0 < j → j < k → (dr.stAt (a + j)).ddsF.length = 0) (hk : 0 < k) :
    (dr.stAt a).vR = (dr.stAt (a + k)).vL := by
  have hRot (x) : finRotate dr.C.length (dr.fin x) = dr.fin (x + 1) := Fin.ext (by rw [finRotate_val]; simp [mod_add_mod])
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; have hV := dr.hVRL (dr.fin a); rwa [hRot a] at hV
    · have hV := dr.hVRL (dr.fin (a + m)); rw [hRot (a + m)] at hV
      have hL : (dr.stAt (a + m + 1)).vL = (dr.stAt (a + (m + 1))).vL :=
        st_val dr (dr.fin_eq (by rw [Nat.add_assoc])) (fun _ st => st.vL)
      exact (ih (fun j h1 h2 => hZ j h1 (by omega)) (by omega)).trans
        ((ddsV_vL_eq_vR_of_zero _ (hZ m (by omega) (by omega))).trans (hV.trans hL))

private lemma ring_fout_eq {D : RVC} (C : SimpleCycle (deepRingEdges D)) (st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i))
    (hNext : ∀ i, C.vertex (finRotate C.length i) = (st i).sNext) (hPrev : ∀ i, C.vertex ((finRotate C.length).symm i) = (st i).sPrev) :
    ∀ i, (st i).fOut = (st (finRotate C.length i)).fIn := fun i =>
  directed_edge_unique D.normalizedCover _ _ (C.vertex i, C.vertex (finRotate C.length i)) (by rw [hNext i]; exact (st i).fOut_dir)
    (by have hP := hPrev (finRotate C.length i); rw [(finRotate C.length).symm_apply_apply] at hP; rw [hP]; exact (st _).fIn_dir)

private theorem coeff_two_faces {D : RVC} {coeff : D.Face → ZMod 2} {cyc : Edge D.center → ZMod 2}
    (hfill : (∑ f : D.Face, coeff f • faceBoundary f) = cyc) {u v : Fin D.m} (hadj : VoronoiAdjacent D.center u v)
    {f1 f2 : D.Face} (hne : f1 ≠ f2) (h1u : u ∈ f1.val) (h1v : v ∈ f1.val) (h2u : u ∈ f2.val) (h2v : v ∈ f2.val) :
    coeff f1 + coeff f2 = cyc (edgeOfAdjacent hadj) := by
  classical
  let e := edgeOfAdjacent hadj; have hEval := congrFun hfill e; rw [Finset.sum_apply] at hEval
  have hFilt : Finset.univ.filter (fun f => touch f e) = {f1, f2} :=
    (eq_of_subset_of_card_le (fun f hf => Finset.mem_filter.mpr ⟨mem_univ _, by
      simp only [mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl <;> simp [touch, e, edgeOfAdjacent, Finset.insert_subset_iff, *]⟩)
      (by rw [card_pair hne]; exact touching_faces_card_le_two D.normalizedCover e)).symm
  have h1 := edgeCoefficient_eq_filter coeff e; unfold edgeCoefficient at h1
  rw [hFilt, Finset.sum_pair hne] at h1; exact h1.symm.trans (by simpa [Pi.smul_apply, smul_eq_mul] using hEval)

private theorem out_in_eq_clean {D : RVC} (dr : RingData D)
    (hOther : ∀ i : Fin dr.C.length, ∃ f2 : D.Face, f2 ≠ (dr.st i).fOut ∧ dr.C.vertex i ∈ f2.val ∧
      dr.C.vertex (finRotate dr.C.length i) ∈ f2.val ∧ ∃ o ∈ BoundarySites D, o ∈ f2.val)
    (coeff : D.Face → ZMod 2) (cyc : Edge D.center → ZMod 2)
    (hfill : (∑ f : D.Face, coeff f • faceBoundary f) = cyc) (hintCyc : ∀ e, cyc e ≠ 0 → e.val ⊆ D.interiorSites) :
    (∀ i, coeff (dr.st i).fOut = cyc (edgeOfAdjacent (adjacent_of_face D (dr.st i).fOut
      (a := dr.C.vertex i) (b := dr.C.vertex (finRotate dr.C.length i))
      (by obtain ⟨_, _, _, _, h, _⟩ := directed_edge_owners D.normalizedCover _ (dr.st i).fOut_dir; rwa [← dr.hNext i] at h)
      (by rw [(dr.st i).fOut_val]; simp) (by rw [(dr.st i).fOut_val, ← dr.hNext i]; simp)))) ∧
    (∀ i, coeff (dr.st i).fIn = cyc (edgeOfAdjacent (adjacent_of_face D (dr.st i).fIn
      (a := dr.C.vertex ((finRotate dr.C.length).symm i)) (b := dr.C.vertex i)
      (by obtain ⟨_, _, _, _, h, _⟩ := directed_edge_owners D.normalizedCover _ (dr.st i).fIn_dir; rwa [← dr.hPrev i] at h)
      (by rw [(dr.st i).fIn_val, ← dr.hPrev i]; simp) (by rw [(dr.st i).fIn_val]; simp)))) := by
  have hZ := interior_cycle_filling_no_untouched_shell D hfill hintCyc
  have hOut (i) : coeff (dr.st i).fOut = cyc (edgeOfAdjacent (adjacent_of_face D (dr.st i).fOut
      (a := dr.C.vertex i) (b := dr.C.vertex (finRotate dr.C.length i))
      (by obtain ⟨_, _, _, _, h, _⟩ := directed_edge_owners D.normalizedCover _ (dr.st i).fOut_dir; rwa [← dr.hNext i] at h)
      (by rw [(dr.st i).fOut_val]; simp) (by rw [(dr.st i).fOut_val, ← dr.hNext i]; simp))) := by
    obtain ⟨f2, hne, h1, h2, o, ho, hof⟩ := hOther i
    have hE := coeff_two_faces hfill (adjacent_of_face D (dr.st i).fOut
      (a := dr.C.vertex i) (b := dr.C.vertex (finRotate dr.C.length i))
      (by obtain ⟨_, _, _, _, h, _⟩ := directed_edge_owners D.normalizedCover _ (dr.st i).fOut_dir; rwa [← dr.hNext i] at h)
      (by rw [(dr.st i).fOut_val]; simp) (by rw [(dr.st i).fOut_val, ← dr.hNext i]; simp))
      hne.symm (by rw [(dr.st i).fOut_val]; simp) (by rw [(dr.st i).fOut_val, ← dr.hNext i]; simp) h1 h2
    rwa [hZ.1 f2 o ho hof, add_zero] at hE
  refine ⟨hOut, fun i => ?_⟩
  let j := (finRotate dr.C.length).symm i; have hRot : finRotate dr.C.length j = i := (finRotate dr.C.length).apply_symm_apply i
  exact (congrArg coeff (by have := dr.hFOutEq j; rw [hRot] at this; exact this.symm)).trans
    ((hOut j).trans (congrArg cyc (Subtype.ext (by dsimp [edgeOfAdjacent]; rw [show (finRotate dr.C.length).symm i = j from rfl, hRot]))))

private theorem clean_ring_of_skel (D : RVC) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0) {K : Nat} (hK : shellCount D = K) :
    ∃ (dr : RingData D) (_ : dr.C.length = K) (s0 : Nat),
      (∀ i : Fin dr.C.length, ∃ f2 : D.Face, f2 ≠ (dr.st i).fOut ∧ dr.C.vertex i ∈ f2.val ∧
        dr.C.vertex (finRotate dr.C.length i) ∈ f2.val ∧ ∃ o ∈ BoundarySites D, o ∈ f2.val) ∧
      (∀ j < K, (cHS D hT ha0 hK 0 false).getD j 0 = 3 + (dr.stAt (s0 + j)).ddsF.length) := by
  classical
  have hPureE : pureShellSites D = ∅ := Finset.card_eq_zero.mp (by have := pureShell_pocket_conservation_of_cover D hT hm30; omega)
  obtain ⟨C, hCLen, st, s0, hImgDS, hNext, hPrev, hS, hVRL, hSh, hIntDeg, hSumDds, hEulerD, hDdsUniq⟩ :=
    deepRing_clean_props D hT ha0 hm30 hPureE (oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0) hK
  let dr : RingData D := ⟨C, st, hImgDS, (deepRingEdges_cycle_covers_all D (deepGraphConnected_of_m30 D hT hm30) C).2,
    hS, hNext, hPrev, ring_fout_eq C st hNext hPrev, hVRL, hDdsUniq, hSumDds, hEulerD⟩
  let P := extractCentralPatchData D hT (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalCoreCover D hT ha0)
  have hSzP : P.size = K := (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.centralPatch_size_eq_shellCount P).trans hK
  have hKP : 0 < K := by rw [← hCLen]; exact C.length_pos
  refine ⟨dr, hCLen, s0, fun i => ?_, fun j hj => ?_⟩
  · let t : Fin K := ⟨(i.val + K - s0 % K) % K, mod_lt _ hKP⟩; let idx := t.cast hSzP.symm
    have hiK : i.val < K := hCLen ▸ i.isLt
    have hV1 : P.vertex idx = C.vertex i := (hSh t).trans (congrArg C.vertex (Fin.ext (by
      change (s0 + t.val) % C.length = i.val
      exact (congrArg (fun m => (s0 + t.val) % m) hCLen).trans (cyc_shift_mod hiK))))
    let tN : Fin K := ⟨(t.val + 1) % K, mod_lt _ hKP⟩
    have hV2 : P.vertex (finRotate P.size idx) = C.vertex (finRotate C.length i) :=
      (show P.vertex (finRotate P.size idx) = shellRing P (tN.cast hK.symm) by
        unfold shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; simp [idx, tN, hSzP])).trans
        ((hSh tN).trans (congrArg C.vertex (Fin.ext (by
          rw [finRotate_val]; have h1 : (s0 + tN.val) % K = (i.val + 1) % K := by
            dsimp [tN, t]; rw [add_mod_mod, show s0 + ((i.val + K - s0 % K) % K + 1) = (s0 + (i.val + K - s0 % K) % K) + 1 by omega,
              Nat.add_mod _ 1 K, cyc_shift_mod hiK, Nat.add_mod i.val 1 K, Nat.mod_eq_of_lt hiK]
          change (s0 + tN.val) % C.length = (i.val + 1) % C.length
          exact (congrArg (fun m => (s0 + tN.val) % m) hCLen).trans (h1.trans (congrArg (fun m => (i.val + 1) % m) hCLen.symm))))))
    have hOv := P.outside_vertices idx; have hB := P.support_outer idx
    refine ⟨P.outsideFace idx, fun heq => by
      have hIn : P.support idx ∈ (st i).fOut.val := by rw [← heq, hOv]; simp
      rw [(st i).fOut_val] at hIn; simp only [mem_insert, Finset.mem_singleton] at hIn
      rcases hIn with hD | h1 | h2
      · exact disjoint_left.mp (disjoint_boundary_deep D) hB (hD ▸ (st i).vR_mem)
      · exact disjoint_left.mp (disjoint_boundary_shell D) (h1 ▸ hB) (hS i)
      · exact disjoint_left.mp (disjoint_boundary_shell D) (h2 ▸ hB) (by rw [← hNext i]; exact hS _),
      by dsimp [dr]; rw [hOv, hV1]; simp, by dsimp [dr]; rw [hOv, hV2]; simp, P.support idx, hB, by rw [hOv]; simp⟩
  · rw [DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD D hT ha0 hK 0 false hj]
    have hR : DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing D hT ha0 hK 0 false ⟨j, hj⟩ = shellRing P ((⟨j, hj⟩ : Fin K).cast hK.symm) := by
      unfold DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing
      dsimp; congr 1; exact Fin.ext (by simp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx, mod_eq_of_lt hj])
    rw [hR, hSh ⟨j, hj⟩, hIntDeg]; exact congrArg (3 + ·) (st_val dr (Fin.ext (by dsimp [dr, RingData.fin]; rw [Nat.zero_add])) (fun _ x => x.ddsF.length))

private theorem d4_ddd_le_two (D : RVC) (hT : ResidualTarget D) (hm30 : D.m = 30) (hd4 : deepCount D = 4) : (dddFaces D).card ≤ 2 := by
  classical
  have hELe : (deepVoronoiEdges D).card ≤ 6 := (card_le_card (show deepVoronoiEdges D ⊆ (DeepSites D).powersetCard 2 from
    fun e he => mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2,
      ((DiskCovering.Geometry.UnitDiskVoronoi.mem_voronoiEdges_iff D.center e).mp (Finset.mem_filter.mp he).1).1⟩)).trans
    (by rw [Finset.card_powersetCard, DeepSites_card, hd4]; decide)
  have hDC := (deep_edge_face_double_count D).1
  have hD := (deep_edge_face_double_count D).2 (deep_euler_of_connected D hT (deepGraphConnected_of_m30 D hT hm30)).1
  rw [hd4] at hD; by_contra hGt; have hF3 : (dddFaces D).card = 3 := by omega
  have hAll : ∃ z ∈ DeepSites D, ∀ f ∈ dddFaces D, z ∈ f.val := by
    by_contra hNo; push Not at hNo
    have hC := (card_le_card (show DeepSites D ⊆ (dddFaces D).biUnion (fun f => DeepSites D \ f.val) from
      fun z hz => let ⟨f, hf, hnf⟩ := hNo z hz; mem_biUnion.mpr ⟨f, hf, mem_sdiff.mpr ⟨hz, hnf⟩⟩)).trans Finset.card_biUnion_le
    rw [Finset.sum_congr rfl (fun f hf => by rw [card_sdiff_of_subset ((mem_dddFaces_iff D f).mp hf), DeepSites_card, hd4, f.card]),
        Finset.sum_const, smul_eq_mul, hF3, DeepSites_card, hd4] at hC; omega
  obtain ⟨z, hzD, hzAll⟩ := hAll
  have hDdd3 : deepDddCount D z = 3 := by
    unfold deepDddCount
    have hSub : dddFaces D ⊆ incidentFaces D z := fun f hf => Finset.mem_filter.mpr ⟨mem_univ _, hzAll f hf⟩
    rw [Finset.inter_eq_right.mpr hSub, hF3]
  have hDD3 : deepDegree D z ≤ 3 := (card_le_card (show neighbors D.center z ∩ DeepSites D ⊆ (DeepSites D).erase z from
    fun _ hw => mem_erase.mpr ⟨(mem_neighbors.mp (mem_inter.mp hw).1).1.symm, (mem_inter.mp hw).2⟩)).trans
    (by rw [card_erase_of_mem hzD, DeepSites_card, hd4])
  have hDds0 : deepDdsCount D z = 0 := by have := deep_dss_run_n2_n3_on_cover D hzD; omega
  have hzInt := DeepSites_subset_interior D hzD; have hk4 := interior_degree_ge_four D hzInt
  have hzNb := (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D z).mp hzInt
  obtain ⟨u, F, hcyc⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle (k := siteDegree D z) D.normalizedCover hzNb rfl
  have huInj : Function.Injective (fun i => (u i).val) := fun i j h => F.injective (by rw [(hcyc i).2, (hcyc j).2, Subtype.ext h])
  have hImg : Finset.univ.image (fun i => (u i).val) = neighbors D.center z :=
    eq_of_subset_of_card_le (fun _ hw => let ⟨i, _, hi⟩ := mem_image.mp hw; hi ▸ mem_neighbors.mpr (u i).property)
      (by rw [Finset.card_image_of_injective _ huInj, Finset.card_univ, Fintype.card_fin]; rfl)
  obtain ⟨f0, hf0⟩ := Finset.card_pos.mp (show 0 < (dddFaces D).card by omega)
  obtain ⟨w, hwF, hwNe⟩ : ∃ w ∈ f0.val, w ≠ z :=
    let ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (f0.val.erase z).card by rw [card_erase_of_mem (hzAll f0 hf0), f0.card]; decide)
    ⟨w, (mem_erase.mp hw).2, (mem_erase.mp hw).1⟩
  obtain ⟨i1, _, hi1⟩ := mem_image.mp (hImg.symm ▸ mem_neighbors.mpr (adjacent_of_face D f0 hwNe.symm (hzAll f0 hf0) hwF))
  obtain ⟨i0, hi0⟩ : ∃ i0, (u i0).val ∉ DeepSites D := by
    by_contra hA; push Not at hA
    have hLe := (card_le_card (show neighbors D.center z ⊆ neighbors D.center z ∩ DeepSites D from fun x hx =>
      let ⟨i, _, hi⟩ := mem_image.mp (hImg.symm ▸ hx); mem_inter.mpr ⟨hx, hi ▸ hA i⟩)).trans hDD3
    exact absurd hLe (by change ¬siteDegree D z ≤ 3; omega)
  have hTrans : ∃ i : Fin (siteDegree D z), (u i).val ∈ DeepSites D ∧ (u (finRotate (siteDegree D z) i)).val ∉ DeepSites D := by
    have hP : ∀ m, (u ((finRotate (siteDegree D z))^[m] i1)).val ∉ DeepSites D →
        ∃ i, (u i).val ∈ DeepSites D ∧ (u (finRotate (siteDegree D z) i)).val ∉ DeepSites D := fun m => by
      induction m with
      | zero => intro h; exact (h (hi1 ▸ (mem_dddFaces_iff D f0).mp hf0 hwF)).elim
      | succ r ih => intro h; by_cases hr : (u ((finRotate (siteDegree D z))^[r] i1)).val ∈ DeepSites D
                     · exact ⟨_, hr, by simpa [Function.iterate_succ_apply'] using h⟩
                     · exact ih hr
    have hIter (m) : ((finRotate (siteDegree D z))^[m] i1).val = (i1.val + m) % siteDegree D z := by
      induction m with | zero => simp [mod_eq_of_lt i1.isLt] | succ r ih => rw [Function.iterate_succ_apply', finRotate_val, ih]; simp [mod_add_mod, Nat.add_assoc]
    exact hP ((i0.val + siteDegree D z - i1.val) % siteDegree D z)
      (by rwa [show (finRotate (siteDegree D z))^[(i0.val + siteDegree D z - i1.val) % siteDegree D z] i1 = i0 from Fin.ext (by rw [hIter]; exact cyc_shift i1.isLt i0.isLt)])
  obtain ⟨i, hD1, hN2⟩ := hTrans
  have hFV : (F i).val.val = {z, (u i).val, (u (finRotate (siteDegree D z) i)).val} := by
    rw [(hcyc i).2, (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hzNb (u i)).complete_faces, (hcyc i).1]
  exact Finset.card_ne_zero.mpr ⟨(F i).val, mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, by rw [hFV]; simp⟩,
    Finset.mem_filter.mpr ⟨mem_univ _, by
      have hSub : ({z, (u i).val} : Finset _) = (F i).val.val ∩ DeepSites D := Finset.ext fun x => by
        rw [mem_inter, hFV]; simp only [mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with rfl|rfl; exact ⟨Or.inl rfl, hzD⟩; exact ⟨Or.inr (Or.inl rfl), hD1⟩,
          fun ⟨h1, h2⟩ => h1.elim Or.inl fun h => h.elim Or.inr fun h3 => (hN2 (h3 ▸ h2)).elim⟩
      rw [← hSub, card_pair (u i).property.1]⟩⟩⟩ hDds0

private def sortTriple (a b c : Nat) : Nat × Nat × Nat :=
  if a ≤ b then if b ≤ c then (a, b, c) else if a ≤ c then (a, c, b) else (c, a, b)
  else if a ≤ c then (b, a, c) else if b ≤ c then (b, c, a) else (c, b, a)

private lemma sortTriple_props {a b c d : Nat} (ha : a < d) (hb : b < d) (hc : c < d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sortTriple a b c ∈ allTriples d ∧ (∀ v, triHasVert (sortTriple a b c) v = true ↔ v = a ∨ v = b ∨ v = c) ∧
    (∀ u v, (triEdges (sortTriple a b c)).contains (normPair u v) = true ↔
      u ≠ v ∧ (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c)) := by
  have hO : (sortTriple a b c).1 < (sortTriple a b c).2.1 ∧ (sortTriple a b c).2.1 < (sortTriple a b c).2.2 ∧ (sortTriple a b c).2.2 < d := by
    unfold sortTriple; split_ifs <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩
  have hS : ({(sortTriple a b c).1, (sortTriple a b c).2.1, (sortTriple a b c).2.2} : Finset Nat) = {a, b, c} := by
    unfold sortTriple; split_ifs <;> (ext x; simp only [mem_insert, Finset.mem_singleton]; first | done | tauto)
  have hM (x) : (x = (sortTriple a b c).1 ∨ x = (sortTriple a b c).2.1 ∨ x = (sortTriple a b c).2.2) ↔ (x = a ∨ x = b ∨ x = c) := by
    simpa only [mem_insert, Finset.mem_singleton, or_assoc] using (show x ∈ ({(sortTriple a b c).1, (sortTriple a b c).2.1, (sortTriple a b c).2.2} : Finset Nat) ↔ x ∈ ({a, b, c} : Finset Nat) by rw [hS])
  refine ⟨mem_flatMap.mpr ⟨(sortTriple a b c).1, mem_range.mpr (by omega), mem_flatMap.mpr ⟨(sortTriple a b c).2.1, mem_range.mpr (by omega),
      List.mem_filterMap.mpr ⟨(sortTriple a b c).2.2, mem_range.mpr hO.2.2, by rw [ite_eq_left ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true hO.1, decide_eq_true hO.2.1⟩)]⟩⟩⟩,
    fun v => by simp only [triHasVert, Bool.or_eq_true, beq_iff_eq, or_assoc]
                exact (by rw [show ((sortTriple a b c).1 = v) ↔ (v = (sortTriple a b c).1) from eq_comm,
                              show ((sortTriple a b c).2.1 = v) ↔ (v = (sortTriple a b c).2.1) from eq_comm,
                              show ((sortTriple a b c).2.2 = v) ↔ (v = (sortTriple a b c).2.2) from eq_comm]; exact hM v),
    fun u v => ?_⟩
  rw [contains_iff_mem]; unfold triEdges normPair; simp only [mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h; split_ifs at h <;> rcases h with h|h|h <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨by omega, (hM _).mp (by tauto), (hM _).mp (by tauto)⟩)
  · rintro ⟨hne, hu, hv⟩; have hU' := (hM u).mpr hu; have hV' := (hM v).mpr hv
    set p := sortTriple a b c; have ⟨h12, h23, _⟩ := hO
    split_ifs <;> rcases hU' with rfl|rfl|rfl <;> rcases hV' with rfl|rfl|rfl <;> first | exact (hne rfl).elim | (simp; done) | omega

private theorem perm_in_chooseK {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), ys.Nodup → (∀ y ∈ ys, y ∈ xs) → ∃ zs ∈ chooseK ys.length xs, zs.Perm ys
  | _, [], _, _ => ⟨[], by simp [chooseK], List.Perm.nil⟩
  | [], _::_, _, hSub => (List.not_mem_nil (hSub _ List.mem_cons_self)).elim
  | x::xs, y::ys, hNd, hSub => by
    by_cases hx : x ∈ y::ys
    · let rem := (y::ys).erase x; have hP := List.perm_cons_erase hx
      have ⟨hNotIn, hRemNd⟩ := List.nodup_cons.mp (hP.nodup_iff.mp hNd)
      obtain ⟨zs, hz, hZp⟩ := perm_in_chooseK xs rem hRemNd fun z hz =>
        (mem_cons.mp (hSub z (List.mem_of_mem_erase hz))).resolve_left fun h => by subst h; exact hNotIn hz
      have hLen : rem.length = ys.length := Nat.succ.inj (by simpa [List.length_cons] using hP.length_eq.symm)
      exact ⟨x::zs, by simp only [List.length_cons, chooseK, mem_append, mem_map]; exact Or.inl ⟨zs, by simpa [hLen] using hz, rfl⟩, (hZp.cons x).trans hP.symm⟩
    · obtain ⟨zs, hz, hZp⟩ := perm_in_chooseK xs (y::ys) hNd fun z hz => (mem_cons.mp (hSub z hz)).resolve_left fun h => hx (h ▸ hz)
      exact ⟨zs, by simp only [List.length_cons, chooseK, mem_append]; exact Or.inr hz, hZp⟩

private def gapList (s K' : Nat) (sOff : Nat → Nat) : List Nat := (List.range s).map fun t => (sOff ((t + 1) % s) + K' - sOff t) % K'
private lemma gapList_at {s K' : Nat} {sOff : Nat → Nat} (t : Nat) (ht : t < s) (h1 : sOff t < K') (h2 : sOff ((t + 1) % s) < K') :
    (gapList s K' sOff).getD t 0 = if sOff t ≤ sOff ((t + 1) % s) then sOff ((t + 1) % s) - sOff t else sOff ((t + 1) % s) + K' - sOff t := by
  simp only [gapList, List.getD, List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some]
  split_ifs
  · rw [show sOff ((t + 1) % s) + K' - sOff t = (sOff ((t + 1) % s) - sOff t) + K' by omega, add_mod_right, mod_eq_of_lt (by omega)]
  · exact mod_eq_of_lt (by omega)

private lemma gapList_sum_pos {s K' tL : Nat} {sOff : Nat → Nat} (_hKP : 0 < K') (hsP : 0 < s)
    (hLt : ∀ t < s, sOff t < K') (h0 : sOff 0 = 0) (htL : tL < s) (hM : ∀ t < tL, sOff t ≤ sOff (t + 1))
    (hP : 0 < sOff tL) (hZ : ∀ t, tL < t → t < s → sOff t = 0) :
    (gapList s K' sOff).sum = K' ∧ ∀ t < s, compPos (gapList s K' sOff) K' t = sOff t := by
  let g := gapList s K' sOff
  have hN0 (m) (h1 : tL ≤ m) (h2 : m < s) : sOff ((m + 1) % s) = 0 := by
    by_cases h : m + 1 < s; · rw [mod_eq_of_lt h]; exact hZ _ (by omega) h
    · rw [show m + 1 = s by omega, Nat.mod_self]; exact h0
  have hTake : ∀ k ≤ s, (g.take k).sum = if k ≤ tL then sOff k else K' := fun k => by
    induction k with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm; have hmL : m < g.length := by simp [g, gapList]; omega
      rw [List.take_succ_eq_append_getElem hmL, ← getD0 hmL, List.sum_append, List.sum_singleton, ih (by omega),
          gapList_at m (by omega) (hLt m (by omega)) (hLt _ (mod_lt _ hsP))]
      by_cases c1 : m < tL
      · have := hM m c1; rw [mod_eq_of_lt (by omega), ite_eq_left this, ite_eq_left (by omega), ite_eq_left (by omega)]; omega
      · by_cases c2 : m = tL
        · rw [c2, hN0 tL le_rfl htL, ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; have := hLt tL htL; omega
        · rw [hZ m (by omega) (by omega), hN0 m (by omega) (by omega), ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  exact ⟨by have h := hTake s le_rfl; have hgl : g.length = s := by simp [g, gapList]
            rw [← hgl, List.take_length] at h; exact h.trans (ite_eq_right (by omega)),
    fun t ht => by unfold compPos; rw [hTake t (le_of_lt ht)]; by_cases h : t ≤ tL
                   · rw [ite_eq_left h, mod_eq_of_lt (hLt t ht)]
                   · rw [ite_eq_right h, Nat.mod_self, hZ t (by omega) ht]⟩

/-- Pure-`Nat` cyclic shift of a monotone sequence on `0..s-1` (`< K'`, not all equal). -/
private lemma cyclic_shift_shape {s K' sh : Nat} (hsP : 0 < s) (hKP : 0 < K') (hSh : sh < s)
    (off : Nat → Nat) (hLt : ∀ k < s, off k < K') (hMono : ∀ a b, a < s → b < s → a ≤ b → off a ≤ off b)
    (hNotEq : off 0 < off (s - 1)) :
    let sOff k := (off ((sh + k) % s) + K' - off sh) % K'
    ∃ tL < s, sOff 0 = 0 ∧ (∀ k, sOff k < K') ∧ (∀ k < tL, sOff k ≤ sOff (k + 1)) ∧ 0 < sOff tL ∧
      (∀ k, tL < k → k < s → sOff k = 0) ∧
      (∀ t < s, ∀ j, 0 < j → j < (gapList s K' sOff).getD t 0 → ∀ t' < s, sOff t' ≠ (sOff t + j) % K') := by
  intro sOff; let p0 := off sh; have hp0 : p0 < K' := hLt sh hSh
  have hOL (k) : sOff k < K' := mod_lt _ hKP
  have hO0 : sOff 0 = 0 := by dsimp [sOff]; simp [mod_eq_of_lt hSh]
  have hOM (k) : sOff k = if p0 ≤ off ((sh + k) % s) then off ((sh + k) % s) - p0 else off ((sh + k) % s) + K' - p0 := by
    have := hLt _ (mod_lt (sh + k) hsP); dsimp [sOff]; split_ifs
    · rw [show off ((sh + k) % s) + K' - p0 = (off ((sh + k) % s) - p0) + K' by omega, add_mod_right, mod_eq_of_lt (by omega)]
    · exact mod_eq_of_lt (by omega)
  have hEx : ∃ k < s, 0 < sOff k := by
    by_cases h0 : off 0 < p0
    · have hsh0 : 0 < sh := Nat.pos_of_ne_zero fun hs0 => by subst hs0; exact lt_irrefl _ h0
      refine ⟨s - sh, by omega, ?_⟩
      have hm : (sh + (s - sh)) % s = 0 := by rw [show sh + (s - sh) = s by omega, Nat.mod_self]
      rw [hOM, hm, ite_eq_right (Nat.not_le_of_gt h0)]; omega
    · refine ⟨s - 1 - sh, by omega, ?_⟩
      have hm : (sh + (s - 1 - sh)) % s = s - 1 := by rw [show sh + (s - 1 - sh) = s - 1 by omega, mod_eq_of_lt (by omega)]
      have h1 := hMono 0 sh hsP hSh (Nat.zero_le _); have h2 := hMono sh (s - 1) hSh (by omega) (by omega)
      rw [hOM, hm, ite_eq_left (by omega)]; omega
  let P : Finset (Fin s) := Finset.univ.filter fun k => 0 < sOff k.val
  have hNE : P.Nonempty := let ⟨k, hk, h⟩ := hEx; ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨mem_univ _, h⟩⟩
  let tL := P.max' hNE; have hPosL : 0 < sOff tL.val := (Finset.mem_filter.mp (Finset.max'_mem P hNE)).2
  have hZ (k) (h1 : tL.val < k) (h2 : k < s) : sOff k = 0 := by
    by_contra hne; exact Nat.not_le_of_gt h1 (Fin.le_def.mp (Finset.le_max' P ⟨k, h2⟩ (Finset.mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hne⟩)))
  have hWrapEq {k1 k2} (h1 : s - sh ≤ k1) (h12 : k1 < k2) (h2 : k2 < s) (hz : sOff k1 = 0) : sOff k2 = 0 := by
    have hm (x) (hx1 : s - sh ≤ x) (hx2 : x < s) : (sh + x) % s = x - (s - sh) := by
      rw [show sh + x = (x - (s - sh)) + s by omega, add_mod_right, mod_eq_of_lt (by omega)]
    have hA := hMono (k1 - (s - sh)) (k2 - (s - sh)) (by omega) (by omega) (by omega)
    have hB := hMono (k2 - (s - sh)) sh (by omega) hSh (by omega)
    have := hOM k1; have := hOM k2; rw [hm k1 h1 (by omega)] at *; rw [hm k2 (by omega) h2] at *
    have := hLt (k1 - (s - sh)) (by omega); have := hLt (k2 - (s - sh)) (by omega); split_ifs at * <;> omega
  have hM (t) (ht : t < tL.val) : sOff t ≤ sOff (t + 1) := by
    rw [hOM t, hOM (t + 1)]
    have hNE' (hS : s - sh ≤ t + 1) (hE : off ((sh + (t + 1)) % s) = p0) : False := by
      have hz1 : sOff (t + 1) = 0 := by rw [hOM (t + 1), hE]; simp
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht) with h | h
      · rw [show t + 1 = tL.val from h] at hz1; omega
      · exact absurd (hWrapEq hS h tL.isLt hz1) (by omega)
    by_cases c1 : t + 1 < s - sh
    · have := hMono sh (sh + t) hSh (by omega) (by omega); have := hMono (sh + t) (sh + (t + 1)) (by omega) (by omega) (by omega)
      rw [mod_eq_of_lt (show sh + t < s by omega), mod_eq_of_lt (show sh + (t + 1) < s by omega)]; split_ifs <;> omega
    · by_cases c2 : s - sh ≤ t
      · have hL1 : t + 1 < s := Nat.lt_of_le_of_lt ht tL.isLt
        have hm1 : (sh + t) % s = t - (s - sh) := by rw [show sh + t = (t - (s - sh)) + s by omega, add_mod_right, mod_eq_of_lt (by omega)]
        have hm2 : (sh + (t + 1)) % s = t + 1 - (s - sh) := by rw [show sh + (t + 1) = (t + 1 - (s - sh)) + s by omega, add_mod_right, mod_eq_of_lt (by omega)]
        have := hMono (t - (s - sh)) (t + 1 - (s - sh)) (by omega) (by omega) (by omega)
        have := hMono (t + 1 - (s - sh)) sh (by omega) hSh (by omega)
        rw [hm1, hm2]; by_cases hE : off (t + 1 - (s - sh)) = p0; · exact (hNE' (by omega) (by rwa [hm2])).elim
        split_ifs <;> omega
      · have hm : (sh + (t + 1)) % s = 0 := by rw [show sh + (t + 1) = s by omega, Nat.mod_self]
        have := hMono sh (sh + t) hSh (by omega) (by omega); have := hMono 0 sh hsP hSh (Nat.zero_le _)
        have := hLt (sh + t) (by omega); rw [mod_eq_of_lt (show sh + t < s by omega), hm]
        by_cases hE : off 0 = p0; · exact (hNE' (by omega) (by rwa [hm])).elim
        split_ifs <;> omega
  have hMle {x y} (hxy : x ≤ y) (hyt : y ≤ tL.val) : sOff x ≤ sOff y := by
    induction y with | zero => simp [Nat.le_zero.mp hxy] | succ m ih =>
      rcases eq_or_lt_of_le hxy with rfl | h; exact le_rfl; exact (ih (by omega) (by omega)).trans (hM m (by omega))
  refine ⟨tL.val, tL.isLt, hO0, hOL, hM, hPosL, hZ, fun t ht j hj1 hj2 t' ht' hEq => ?_⟩
  rw [gapList_at t ht (hOL t) (hOL _)] at hj2
  have := hOL t; have := hOL ((t + 1) % s); have := hOL t'
  by_cases htl : t = tL.val
  · subst htl
    have hN0 : sOff ((tL.val + 1) % s) = 0 := by
      by_cases h : tL.val + 1 < s; · rw [mod_eq_of_lt h]; exact hZ _ (by omega) h
      · rw [show tL.val + 1 = s by omega, Nat.mod_self]; exact hO0
    rw [hN0, ite_eq_right (by omega)] at hj2
    have hLe : sOff t' ≤ sOff tL.val := by by_cases h : t' ≤ tL.val; exact hMle h le_rfl; rw [hZ t' (by omega) ht']; exact Nat.zero_le _
    by_cases cW : sOff tL.val + j < K'
    · rw [mod_eq_of_lt cW] at hEq; omega
    · rw [(Nat.mod_eq_sub_mod (by omega)).trans (mod_eq_of_lt (by omega))] at hEq; omega
  · by_cases hlt : t < tL.val
    · have hS1 : t + 1 < s := by have := tL.isLt; omega
      have hMt := hM t hlt; have hOL1 := hOL (t + 1); rw [mod_eq_of_lt hS1] at hj2; rw [ite_eq_left hMt] at hj2
      rw [mod_eq_of_lt (by omega)] at hEq
      by_cases h1 : t' ≤ t; · have := hMle h1 (by omega); omega
      · by_cases h2 : t' ≤ tL.val; · have := hMle (show t + 1 ≤ t' by omega) h2; omega
        · rw [hZ t' (by omega) ht'] at hEq; omega
    · by_cases c : t + 1 < s
      · have hN0 : sOff ((t + 1) % s) = 0 := by rw [mod_eq_of_lt c]; exact hZ _ (by omega) c
        rw [hZ t (by omega) ht, hN0, ite_eq_left le_rfl] at hj2; omega
      · have hN0 : sOff ((t + 1) % s) = 0 := by rw [show t + 1 = s by omega, Nat.mod_self]; exact hO0
        rw [hZ t (by omega) ht, hN0, ite_eq_left le_rfl] at hj2; omega

private theorem evalWalkComp_some {d K' s dMin dMax tL : Nat} (hKP : 0 < K') (hsP : 0 < s)
    {T dInt : List Nat} {es : List (Nat × Nat)} {noAdj44 : Bool} (hTL : T.length = s)
    (sOff sR : Nat → Nat) (hLt : ∀ t < s, sOff t < K') (h0 : sOff 0 = 0) (htL : tL < s)
    (hM : ∀ t < tL, sOff t ≤ sOff (t + 1)) (hP : 0 < sOff tL) (hZ : ∀ t, tL < t → t < s → sOff t = 0)
    (hR0 : ∀ t < s, sOff ((t + s - 1) % s) ≠ sOff t → sR t = 0)
    (hRSucc : ∀ t < s, sOff t = sOff ((t + 1) % s) → sR ((t + 1) % s) = sR t + 1)
    (hRunNoDup : ∀ t < s, ∀ m ≤ sR t, ∀ j < s, sOff j = sOff t → sR j = m → T.getD j 0 ≠ T.getD ((t + 1) % s) 0)
    (hDegBnd : ∀ z < d, let dg := dInt.getD z 0 + ((List.range K').filter (compShellSees T (gapList s K' sOff) K' z)).length; dMin ≤ dg ∧ dg ≤ dMax)
    (hNoAdj : noAdj44 = true → ∀ p ∈ es, !(dInt.getD p.1 0 + ((List.range K').filter (compShellSees T (gapList s K' sOff) K' p.1)).length == 4 &&
        dInt.getD p.2 0 + ((List.range K').filter (compShellSees T (gapList s K' sOff) K' p.2)).length == 4) = true) :
    let g := gapList s K' sOff
    g ∈ compositions s K' ∧ (∀ t < s, compPos g K' t = sOff t) ∧
    evalWalkComp d T dInt es K' dMin dMax noAdj44 false g = some (canonHShell (compHArray g K')) := by
  intro g; obtain ⟨hSum, hPos⟩ := gapList_sum_pos hKP hsP hLt h0 htL hM hP hZ
  have hGapNe0 (t) (ht : t < s) : 0 < g.getD t 0 ↔ sOff t ≠ sOff ((t + 1) % s) := by
    rw [gapList_at t ht (hLt t ht) (hLt _ (mod_lt _ hsP))]; have := hLt t ht; have := hLt ((t + 1) % s) (mod_lt _ hsP); split_ifs <;> omega
  refine ⟨mem_compositions s K' g hsP (by simp [g, gapList]) hSum, hPos, ?_⟩
  have hFindEx : ((List.range s).find? fun t => 0 < g.getD ((t + s - 1) % s) 0).isSome = true := by
    rw [List.find?_isSome]; refine ⟨(tL + 1) % s, mem_range.mpr (mod_lt _ hsP), decide_eq_true ?_⟩
    rw [mod_succ_pred htL, gapList_at tL htL (hLt tL htL) (hLt _ (mod_lt _ hsP))]
    have hN0 : sOff ((tL + 1) % s) = 0 := by
      by_cases h : tL + 1 < s
      · rw [mod_eq_of_lt h]; exact hZ _ (by omega) h
      · rw [show tL + 1 = s by omega, Nat.mod_self]; exact h0
    rw [hN0, ite_eq_right (by omega)]; have := hLt tL htL; omega
  unfold evalWalkComp; simp only [hTL]; obtain ⟨t0, ht0Eq⟩ := Option.isSome_iff_exists.mp hFindEx; rw [ht0Eq]; dsimp only
  have ht0Lt := mem_range.mp (List.mem_of_find?_eq_some ht0Eq)
  have ht0R0 : sR t0 = 0 := hR0 t0 ht0Lt (by have h := (hGapNe0 _ (mod_lt _ hsP)).mp (by simpa using List.find?_some ht0Eq); rwa [mod_pred_succ ht0Lt] at h)
  have hRunTrue : compRunNodup T g t0 = true := by
    unfold compRunNodup; simp only [hTL]
    let stepFn (st : Bool × List Nat) (off : Nat) : Bool × List Nat :=
      let t := (t0 + off) % s; let v := T.getD ((t + 1) % s) 0
      (st.1 && !st.2.contains v, if 0 < g.getD t 0 && off + 1 < s then [v] else v :: st.2)
    have hInv : ∀ k ≤ s, let st := (List.range k).foldl stepFn (true, [T.getD t0 0])
        st.1 = true ∧ (k < s → ∀ x ∈ st.2, ∃ m ≤ sR ((t0 + k) % s), ∃ j < s, sOff j = sOff ((t0 + k) % s) ∧ sR j = m ∧ x = T.getD j 0) := fun k => by
      induction k with
      | zero => intro _; exact ⟨rfl, fun _ x hx => by simp at hx; exact ⟨0, Nat.zero_le _, t0, ht0Lt, by simp [mod_eq_of_lt ht0Lt], ht0R0, by simp [hx]⟩⟩
      | succ m ih =>
        intro hm; obtain ⟨hOk, hRun⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := (List.range m).foldl stepFn (true, [T.getD t0 0]); set t := (t0 + m) % s
        have htLt := mod_lt (t0 + m) hsP; have hSE : (t + 1) % s = (t0 + (m + 1)) % s := by dsimp [t]; rw [mod_add_mod, Nat.add_assoc]
        have hNotIn : st.2.contains (T.getD ((t + 1) % s) 0) = false := Bool.eq_false_iff.mpr fun hC =>
          let ⟨mr, hmr, j, hjL, hjO, hjR, hjX⟩ := hRun (by omega) _ (contains_iff_mem.mp hC); hRunNoDup t htLt mr hmr j hjL hjO hjR hjX.symm
        refine ⟨by dsimp [stepFn]; rw [hOk, hNotIn]; rfl, fun hmL x hx => ?_⟩
        have hStepEq : (stepFn st m).2 = if 0 < g.getD t 0 && m + 1 < s then [T.getD ((t0 + (m + 1)) % s) 0] else T.getD ((t0 + (m + 1)) % s) 0 :: st.2 := by
          change (if 0 < g.getD ((t0 + m) % s) 0 && m + 1 < s then [T.getD (((t0 + m) % s + 1) % s) 0] else T.getD (((t0 + m) % s + 1) % s) 0 :: st.2) = _
          rw [show (t0 + m) % s = t from rfl, hSE]
        by_cases hgP : 0 < g.getD t 0
        · rw [hStepEq, ite_eq_left ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true hgP, decide_eq_true hmL⟩)] at hx
          have hRN0 := hR0 ((t + 1) % s) (mod_lt _ hsP) (by rw [mod_succ_pred htLt]; exact (hGapNe0 t htLt).mp hgP)
          rw [hSE] at hRN0; exact ⟨0, by rw [hRN0], _, mod_lt _ hsP, rfl, hRN0, List.mem_singleton.mp hx⟩
        · rw [hStepEq, ite_eq_right (by rw [Bool.and_eq_true, decide_eq_true_eq]; exact fun h => hgP h.1)] at hx
          have hOE : sOff t = sOff ((t + 1) % s) := by by_contra h; exact hgP ((hGapNe0 t htLt).mpr h)
          have hRN := hRSucc t htLt hOE; rw [hSE] at hOE hRN
          rcases mem_cons.mp hx with rfl | hxO
          · exact ⟨sR t + 1, by rw [hRN], _, mod_lt _ hsP, rfl, hRN, rfl⟩
          · obtain ⟨mr, hmr, j, hjL, hjO, hjR, hjX⟩ := hRun (by omega) x hxO; exact ⟨mr, by rw [hRN]; omega, j, hjL, hjO.trans hOE, hjR, hjX⟩
    exact (hInv s le_rfl).1
  have hBnd : ((List.range d).map fun z => dInt.getD z 0 + ((List.range K').filter (compShellSees T g K' z)).length).all (fun dg => decide (dMin ≤ dg ∧ dg ≤ dMax)) = true :=
    all_eq_true.mpr fun _ hd' => let ⟨z, hz, hE⟩ := mem_map.mp hd'; hE ▸ decide_eq_true (hDegBnd z (mem_range.mp hz))
  have hNoA : (noAdj44 && es.any fun p =>
      (((List.range d).map fun z => dInt.getD z 0 + ((List.range K').filter (compShellSees T g K' z)).length).getD p.1 0 == 4 &&
       ((List.range d).map fun z => dInt.getD z 0 + ((List.range K').filter (compShellSees T g K' z)).length).getD p.2 0 == 4)) = false := by
    cases hA : noAdj44 with | false => simp | true =>
      simp only [Bool.true_and, List.any_eq_false]; intro p hp; have hOk := hNoAdj hA p hp
      by_contra hT'; simp only [Bool.and_eq_true, beq_iff_eq] at hT'
      have hG (z) : ((List.range d).map fun w => dInt.getD w 0 + ((List.range K').filter (compShellSees T g K' w)).length).getD z 0 =
          if z < d then dInt.getD z 0 + ((List.range K').filter (compShellSees T g K' z)).length else 0 := by
        by_cases hz : z < d
        · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hz, ite_eq_left hz]; rfl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by rw [length_range]; omega), ite_eq_right hz]; rfl
      have h1' := hT'.1; rw [hG p.1] at h1'; have h2' := hT'.2; rw [hG p.2] at h2'
      have h1 : p.1 < d := by by_contra hn; rw [ite_eq_right hn] at h1'; omega
      have h2 : p.2 < d := by by_contra hn; rw [ite_eq_right hn] at h2'; omega
      rw [ite_eq_left h1] at h1'; rw [ite_eq_left h2] at h2'; rw [h1', h2'] at hOk; simp at hOk
  rw [hRunTrue, hBnd, hNoA]; simp

private lemma compHArray_size (g : List Nat) (K' : Nat) : (compHArray g K').size = K' := by
  unfold compHArray
  have : ∀ (xs : List Nat) (a : Array Nat), a.size = K' →
      (xs.foldl (fun a t => a.set! (compPos g K' t) (a.getD (compPos g K' t) 0 + 1)) a).size = K' := fun xs => by
    induction xs with | nil => exact fun _ h => h | cons _ _ ih => exact fun a h => ih _ (by simp [h])
  exact this _ _ (by simp)

private lemma compHArray_getD {g : List Nat} {K' : Nat} (_hKP : 0 < K') {i : Nat} (hi : i < K') :
    (compHArray g K').getD i 0 = 3 + ((List.range g.length).filter fun t => compPos g K' t == i).length := by
  unfold compHArray
  have hInv : ∀ k ≤ g.length,
      let a := (List.range k).foldl (fun a t => a.set! (compPos g K' t) (a.getD (compPos g K' t) 0 + 1)) (Array.replicate K' 3)
      a.size = K' ∧ ∀ j < K', a.getD j 0 = 3 + ((List.range k).filter fun t => compPos g K' t == j).length := fun k => by
    induction k with
    | zero => intro _; exact ⟨by simp, fun j hj => by simp [Array.getD, hj]⟩
    | succ m ih =>
      intro hm; obtain ⟨hSz, hGet⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set a := (List.range m).foldl (fun a t => a.set! (compPos g K' t) (a.getD (compPos g K' t) 0 + 1)) (Array.replicate K' 3)
      refine ⟨by simp [hSz], fun j hj => ?_⟩
      let p := compPos g K' m; let v := a.getD p 0 + 1
      have hSet : (a.set! p v).getD j 0 = if j = p then v else a.getD j 0 := by
        have hA : (a.set! p v).size = K' := by simp [hSz]
        have hJ : j < (a.set! p v).size := by omega
        have hG : (a.set! p v).getD j 0 = (a.set! p v)[j]'hJ := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hJ]; rfl
        rw [hG, getElem_set!_eq a p v j (by omega)]
        by_cases hjm : j = p
        · rw [ite_eq_left hjm, ite_eq_left hjm]
        · rw [ite_eq_right hjm, ite_eq_right hjm, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show j < a.size by omega)]; rfl
      rw [hSet, List.filter_append, List.length_append]
      by_cases hjm : p = j
      · rw [ite_eq_left hjm.symm]; dsimp [v]; rw [hGet p (hjm ▸ hj)]
        rw [show ([m].filter fun t => compPos g K' t == j) = [m] from List.filter_cons_of_pos (by simp [show compPos g K' m = j from hjm])]
        simp only [List.length_singleton, hjm]; omega
      · rw [ite_eq_right (Ne.symm hjm), hGet j hj]
        rw [show ([m].filter fun t => compPos g K' t == j) = [] from List.filter_cons_of_neg (by simp [show compPos g K' m ≠ j from hjm])]
        simp only [List.length_nil, Nat.add_zero]
  exact (hInv g.length le_rfl).2 i hi

private lemma prev_pos_ddsF {D : RVC} (dr : RingData D) {i a0 : Fin dr.C.length} (_h0 : (dr.st i).ddsF.length = 0) (ha0 : 0 < (dr.st a0).ddsF.length) :
    ∃ kM, 0 < kM ∧ kM ≤ dr.C.length ∧ let a := (i.val + dr.C.length - kM) % dr.C.length
      0 < (dr.stAt a).ddsF.length ∧ (a + kM) % dr.C.length = i.val ∧
      (∀ j, 0 < j → j < kM → (dr.stAt (a + j)).ddsF.length = 0) ∧ (dr.stAt a).vR = (dr.st i).vL := by
  classical
  have hCP := dr.C.length_pos
  have hEx : ∃ k, 0 < k ∧ k ≤ dr.C.length ∧ 0 < (dr.stAt (i.val + dr.C.length - k)).ddsF.length := by
    let k0 := if a0.val < i.val then i.val - a0.val else i.val + dr.C.length - a0.val
    refine ⟨k0, by dsimp [k0]; split_ifs <;> have := a0.isLt <;> omega, by dsimp [k0]; split_ifs <;> have := i.isLt <;> omega, ?_⟩
    rw [st_val dr (show dr.fin (i.val + dr.C.length - k0) = a0 from Fin.ext (by
      simp only [Nat.zero_add]; dsimp [k0]; split_ifs
      · rw [show i.val + dr.C.length - (i.val - a0.val) = a0.val + dr.C.length by omega, add_mod_right, mod_eq_of_lt a0.isLt]
      · rw [show i.val + dr.C.length - (i.val + dr.C.length - a0.val) = a0.val by have := a0.isLt; omega, mod_eq_of_lt a0.isLt])) (fun _ st => st.ddsF.length)]
    exact ha0
  let kM := Nat.find hEx; have ⟨hkP, hkLe, hkNZ⟩ := Nat.find_spec hEx; let a := (i.val + dr.C.length - kM) % dr.C.length
  have hEnd : (a + kM) % dr.C.length = i.val := by
    dsimp [a]; rw [mod_add_mod, show i.val + dr.C.length - kM + kM = i.val + dr.C.length by omega, add_mod_right, mod_eq_of_lt i.isLt]
  have hMin (j) (h1 : 0 < j) (h2 : j < kM) : (dr.stAt (a + j)).ddsF.length = 0 := by
    by_contra hne; exact Nat.find_min hEx (by omega : kM - j < kM) ⟨by omega, by omega, by
      have hEqN : i.val + dr.C.length - kM + j = i.val + dr.C.length - (kM - j) := by omega
      have hEq := st_val dr (dr.fin_eq ((Nat.mod_add_mod (i.val + dr.C.length - kM) dr.C.length j).trans (congrArg (· % dr.C.length) hEqN))) (fun _ st => st.ddsF.length)
      exact Nat.pos_of_ne_zero (hEq ▸ hne)⟩
  exact ⟨kM, hkP, hkLe,
    by rw [st_val dr (dr.fin_eq (Nat.mod_mod _ _)) (fun _ st => st.ddsF.length)]; exact hkNZ,
    hEnd, hMin, (zero_chain_vRL dr a kM hMin hkP).trans (st_val dr (Fin.ext (by simp [hEnd])) (fun _ st => st.vL))⟩

private lemma second_face_deep {D : RVC} (fc : D.Face) {u v : Fin D.m}
    (huD : u ∈ DeepSites D) (hvD : v ∈ DeepSites D) (huv : u ≠ v) (huf : u ∈ fc.val) (hvf : v ∈ fc.val) :
    ∃ fc2 : D.Face, fc2 ≠ fc ∧ u ∈ fc2.val ∧ v ∈ fc2.val ∧ (fc2 ∈ ddsFaces D ∨ fc2 ∈ dddFaces D) ∧
      (∀ fc3 : D.Face, u ∈ fc3.val → v ∈ fc3.val → fc3 = fc ∨ fc3 = fc2) := by
  classical
  obtain ⟨fc2, hne, hu2, hv2⟩ := interior_edge_second_face_of_mem D (DeepSites_subset_interior D huD) fc huf hvf huv
  have hG2 : 2 ≤ (fc2.val ∩ DeepSites D).card := card_pair huv ▸ card_le_card (fun x hx => by simp at hx; rcases hx with rfl|rfl <;> exact mem_inter.mpr ⟨‹_›, ‹_›⟩)
  have hL3 : (fc2.val ∩ DeepSites D).card ≤ 3 := (card_le_card inter_subset_left).trans fc2.card.le
  refine ⟨fc2, hne, hu2, hv2, (show (fc2.val ∩ DeepSites D).card = 2 ∨ (fc2.val ∩ DeepSites D).card = 3 by omega).imp
    (fun h => Finset.mem_filter.mpr ⟨mem_univ _, h⟩) (fun h => Finset.mem_filter.mpr ⟨mem_univ _, h⟩), fun fc3 hu3 hv3 => ?_⟩
  by_contra hNot; push Not at hNot; let e := edgeOfAdjacent (adjacent_of_face D fc huv huf hvf)
  have hC := (card_le_card (show ({fc, fc2, fc3} : Finset D.Face) ⊆ Finset.univ.filter (fun g => touch g e) from
    fun g hg => Finset.mem_filter.mpr ⟨mem_univ _, by simp only [mem_insert, Finset.mem_singleton] at hg; rcases hg with rfl|rfl|rfl <;> simp [touch, e, edgeOfAdjacent, Finset.insert_subset_iff, *]⟩)).trans
    (touching_faces_card_le_two D.normalizedCover e)
  rw [card_insert_of_notMem (by simp [hne.symm, hNot.1.symm]), card_insert_of_notMem (by simp [hNot.2.symm]), card_singleton] at hC; omega

private structure WalkCtx (D : RVC) (dr : RingData D) (d s : Nat) where
  hsP : 0 < s
  stp : List (CycleDDSStep D dr.C dr.st 0)
  hStpLen : stp.length = s
  hMono : ∀ t1 t2 (h1 : t1 < stp.length) (h2 : t2 < stp.length), t1 < t2 →
    (stp[t1]'h1).off < (stp[t2]'h2).off ∨ ((stp[t1]'h1).off = (stp[t2]'h2).off ∧ (stp[t1]'h1).r < (stp[t2]'h2).r)
  hCov : ∀ o (_ : o < dr.C.length) r, r < (dr.stAt o).ddsF.length → ∃ t, ∃ (ht : t < stp.length), (stp[t]'ht).off = o ∧ (stp[t]'ht).r = r
  hStepDir : ∀ t (ht : t < stp.length), ((stp[t]'ht).v, (stp[t]'ht).u) ∈ directedEdges (positiveTriangle (stp[t]'ht).face)
  hStepNe : ∀ t (ht : t < stp.length), (stp[t]'ht).u ≠ (stp[t]'ht).v
  hU_mem : ∀ t (ht : t < stp.length), (stp[t]'ht).u ∈ DeepSites D
  hV_mem : ∀ t (ht : t < stp.length), (stp[t]'ht).v ∈ DeepSites D
  hStepFH : ∀ t (ht : t < stp.length), (stp[t]'ht).u ∈ (stp[t]'ht).face.val ∧ (stp[t]'ht).v ∈ (stp[t]'ht).face.val
  hFaceInj : ∀ t1 t2 (h1 : t1 < stp.length) (h2 : t2 < stp.length), (stp[t1]'h1).face = (stp[t2]'h2).face → t1 = t2
  hFaceSurj : ∀ fc ∈ ddsFaces D, ∃ t, ∃ (ht : t < stp.length), (stp[t]'ht).face = fc
  hStepNext : ∀ t (ht : t < stp.length), (stp[t]'ht).v = (stp[(t + 1) % stp.length]'(mod_lt _ (by omega))).u
  eD : List (Fin D.m)
  heD_nd : eD.Nodup
  heD_len : eD.length = d
  heD_mem : ∀ z, z ∈ eD ↔ z ∈ DeepSites D
  W0 : List Nat
  hW0Len : W0.length = s
  hW0At : ∀ t (ht : t < s), W0.getD t 0 = eD.idxOf (stp[t]'(by omega)).u
  hW0Lt : ∀ x ∈ W0, x < d
  hDflt : Fin D.m

private abbrev WalkCtx.step {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s) (k : Nat) :=
  ctx.stp[k % s]'(by rw [ctx.hStpLen]; exact mod_lt _ ctx.hsP)
private lemma WalkCtx.covSh {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s) {sh : Nat} (hSh : sh < s)
    {o r : Nat} (ho : o < dr.C.length) (hr : r < (dr.stAt o).ddsF.length) : ∃ k < s, (ctx.step (sh + k)).off = o ∧ (ctx.step (sh + k)).r = r := by
  obtain ⟨t, ht, hO, hR⟩ := ctx.hCov o ho r hr; have hM : (sh + (t + s - sh) % s) % s = t := cyc_shift hSh (by rw [← ctx.hStpLen]; exact ht)
  exact ⟨(t + s - sh) % s, mod_lt _ ctx.hsP, by simp [WalkCtx.step, hM, hO], by simp [WalkCtx.step, hM, hR]⟩
private lemma WalkCtx.idxLt {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s) {z : Fin D.m} (hz : z ∈ DeepSites D) : ctx.eD.idxOf z < d :=
  (List.idxOf_lt_length_of_mem ((ctx.heD_mem z).mpr hz)).trans_eq ctx.heD_len
private lemma WalkCtx.idxGetD {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s) {z : Fin D.m} (hz : z ∈ DeepSites D) :
    ctx.eD.getD (ctx.eD.idxOf z) ctx.hDflt = z := by
  have hl : ctx.eD.idxOf z < ctx.eD.length := by rw [ctx.heD_len]; exact ctx.idxLt hz
  simp [List.getD, hl]
private lemma WalkCtx.lexLt {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s) {t1 t2 : Nat} (h1 : t1 < ctx.stp.length) (h2 : t2 < ctx.stp.length)
    (hL : (ctx.stp[t1]'h1).off < (ctx.stp[t2]'h2).off ∨ ((ctx.stp[t1]'h1).off = (ctx.stp[t2]'h2).off ∧ (ctx.stp[t1]'h1).r < (ctx.stp[t2]'h2).r)) : t1 < t2 := by
  by_contra hGe; rcases eq_or_lt_of_le (Nat.le_of_not_lt hGe) with rfl | hGt
  · rcases hL with h | ⟨_, h⟩ <;> omega
  · rcases ctx.hMono t2 t1 h2 h1 hGt with h | ⟨hE, h⟩ <;> rcases hL with h' | ⟨hE', h'⟩ <;> omega

private lemma walkCtx_stepEnds {D : RVC} {dr : RingData D} (i : Fin dr.C.length) (r : Nat) (hr : r < (dr.st i).ddsF.length) :
    (r = 0 → (dr.st i).ddsV[r]'(by rw [(dr.st i).hLen]; omega) = (dr.st i).vL) ∧
    (r + 1 = (dr.st i).ddsF.length → (dr.st i).ddsV[r + 1]'(by rw [(dr.st i).hLen]; omega) = (dr.st i).vR) :=
  ⟨fun h0 => by subst h0; have h := (dr.st i).ddsV_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [(dr.st i).hLen]; omega)] at h; exact Option.some.inj h,
   fun hE => by have h := (dr.st i).ddsV_last; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [(dr.st i).hLen]; omega)] at h
                simp only [show (dr.st i).ddsV.length - 1 = r + 1 by rw [(dr.st i).hLen]; omega] at h; exact Option.some.inj h⟩
private lemma step_u_eq {D : RVC} {dr : RingData D} (p : CycleDDSStep D dr.C dr.st 0) {o r : Nat} (ho : p.off = o) (hr : p.r = r) (hr' : r < (dr.stAt o).ddsF.length) :
    p.u = (dr.stAt o).ddsV[r]'(by rw [(dr.stAt o).hLen]; omega) := by cases p; dsimp [CycleDDSStep.u] at ho hr ⊢; subst ho; subst hr; rfl
private lemma step_v_eq {D : RVC} {dr : RingData D} (p : CycleDDSStep D dr.C dr.st 0) {o r : Nat} (ho : p.off = o) (hr : p.r = r) (hr' : r < (dr.stAt o).ddsF.length) :
    p.v = (dr.stAt o).ddsV[r + 1]'(by rw [(dr.stAt o).hLen]; omega) := by cases p; dsimp [CycleDDSStep.v] at ho hr ⊢; subst ho; subst hr; rfl
private lemma step_face_eq {D : RVC} {dr : RingData D} (p : CycleDDSStep D dr.C dr.st 0) {o r : Nat} (ho : p.off = o) (hr : p.r = r) (hr' : r < (dr.stAt o).ddsF.length) :
    p.face = (dr.stAt o).ddsF[r]'hr' := by cases p; dsimp [CycleDDSStep.face] at ho hr ⊢; subst ho; subst hr; rfl
private lemma step_u_vL {D : RVC} {dr : RingData D} (p : CycleDDSStep D dr.C dr.st 0) {o : Nat} (ho : p.off = o) (h0 : p.r = 0) : p.u = (dr.stAt o).vL := by
  cases p with | mk o' ho' r hr => dsimp at ho h0; subst ho; exact (walkCtx_stepEnds _ r hr).1 h0
private lemma step_v_vR {D : RVC} {dr : RingData D} (p : CycleDDSStep D dr.C dr.st 0) {o : Nat} (ho : p.off = o) (hE : p.r + 1 = (dr.stAt o).ddsF.length) : p.v = (dr.stAt o).vR := by
  cases p with | mk o' ho' r hr => dsimp at ho hE; subst ho; exact (walkCtx_stepEnds _ r hr).2 hE

private lemma walkCtx_zOf {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s)
    (mp : List Nat) (hNd : mp.Nodup) (hLn : mp.length = d) (hLt : ∀ x ∈ mp, x < d) :
    let zOf v := ctx.eD.getD (mp.getD v 0) ctx.hDflt
    (∀ x < d, x ∈ mp) ∧ (∀ v < d, zOf v ∈ DeepSites D) ∧ (∀ v < d, mp.idxOf (ctx.eD.idxOf (zOf v)) = v) ∧
    (∀ {v1 v2}, v1 < d → v2 < d → zOf v1 = zOf v2 → v1 = v2) ∧ (∀ {z}, z ∈ DeepSites D → ∃ v < d, zOf v = z) := by
  have hSurj (x) (hx : x < d) : x ∈ mp := mem_toFinset.mp (eq_of_subset_of_card_le
    (fun y hy => mem_range.mpr (hLt y (mem_toFinset.mp hy))) (by rw [Finset.card_range, toFinset_card_of_nodup hNd, hLn]) ▸ mem_range.mpr hx)
  have hAt (v) (hv : v < d) : ∃ (h1 : mp.getD v 0 < ctx.eD.length), ctx.eD.getD (mp.getD v 0) ctx.hDflt = ctx.eD[mp.getD v 0]'h1 := by
    have hvM : v < mp.length := hv.trans_eq hLn.symm
    have h1 : mp.getD v 0 < ctx.eD.length := (show mp.getD v 0 < d by rw [getD0 hvM]; exact hLt _ (getElem_mem hvM)).trans_eq ctx.heD_len.symm
    exact ⟨h1, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl⟩
  have hZ2 (v) (hv : v < d) : mp.idxOf (ctx.eD.idxOf (ctx.eD.getD (mp.getD v 0) ctx.hDflt)) = v := by
    obtain ⟨h1, hE⟩ := hAt v hv; rw [hE, List.Nodup.idxOf_getElem ctx.heD_nd _ h1, getD0 (hv.trans_eq hLn.symm), List.Nodup.idxOf_getElem hNd v _]
  exact ⟨hSurj, fun v hv => by obtain ⟨h1, hE⟩ := hAt v hv; dsimp only; rw [hE]; exact (ctx.heD_mem _).mp (getElem_mem h1), hZ2,
    fun h1 h2 hE => by dsimp only at hE; rw [← hZ2 _ h1, ← hZ2 _ h2, hE],
    fun {z} hz => let hv := List.idxOf_lt_length_of_mem (hSurj _ (ctx.idxLt hz))
      ⟨_, hLn ▸ hv, by dsimp only; rw [getD0 hv, List.getElem_idxOf, ctx.idxGetD hz]⟩⟩

private lemma walkCtx_rotAt {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s) (a k : Nat) (ha : a < s) (hk : k < s) :
    (ctx.W0.drop a ++ ctx.W0.take a).getD k 0 = ctx.W0.getD ((a + k) % s) 0 := by
  have hsP := ctx.hsP; rw [getD0 (by simp [ctx.hW0Len]; omega), getD0 (by rw [ctx.hW0Len]; exact mod_lt _ hsP)]
  by_cases c : k < s - a
  · rw [List.getElem_append_left (by simp [ctx.hW0Len]; omega), List.getElem_drop]; congr 1; exact (mod_eq_of_lt (by omega)).symm
  · rw [List.getElem_append_right (by simp [ctx.hW0Len]; omega), List.getElem_take]
    congr 1; rw [List.length_drop, ctx.hW0Len, show a + k = (k - (s - a)) + s by omega, add_mod_right, mod_eq_of_lt (by omega)]

private lemma walkCtx_stepMatch {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s)
    (sh : Nat) (mp T : List Nat) (hSh : sh < s) (hNd : mp.Nodup) (hLn : mp.length = d) (hLt : ∀ x ∈ mp, x < d)
    (hRel : (ctx.W0.drop sh ++ ctx.W0.take sh).map mp.idxOf = T) :
    let zOf v := ctx.eD.getD (mp.getD v 0) ctx.hDflt
    T.length = s ∧ (∀ k < s, T.getD k 0 < d) ∧ (∀ k < s, (ctx.step (sh + k)).u = zOf (T.getD k 0)) ∧
    (∀ k < s, (ctx.step (sh + k)).v = zOf (T.getD ((k + 1) % s) 0)) ∧ (∀ v < d, deepBranchCount D (zOf v) = T.count v) := by
  have hsP := ctx.hsP; have ⟨hMpS, hZMem, _, hZInj, _⟩ := walkCtx_zOf ctx mp hNd hLn hLt
  have hTL : T.length = s := by rw [← hRel, length_map, List.length_append, List.length_drop, List.length_take, ctx.hW0Len]; omega
  have hTAt (k) (hk : k < s) : T.getD k 0 = mp.idxOf (ctx.W0.getD ((sh + k) % s) 0) := by
    rw [← hRel, getD0 (by rw [length_map]; simp [ctx.hW0Len]; omega), getElem_map, ← getD0 (by simp [ctx.hW0Len]; omega), walkCtx_rotAt ctx sh k hSh hk]
  have hTLt (k) (hk : k < s) : T.getD k 0 < d := by
    rw [hTAt k hk, ctx.hW0At _ (mod_lt _ hsP)]; exact (List.idxOf_lt_length_of_mem (hMpS _ (ctx.idxLt (ctx.hU_mem _ _)))).trans_eq hLn
  have hUAt (k) (hk : k < s) : (ctx.step (sh + k)).u = ctx.eD.getD (mp.getD (T.getD k 0) 0) ctx.hDflt := by
    rw [hTAt k hk, ctx.hW0At _ (mod_lt _ hsP)]
    have hV : mp.idxOf (ctx.eD.idxOf (ctx.step (sh + k)).u) < mp.length :=
      List.idxOf_lt_length_of_mem (hMpS _ (ctx.idxLt (ctx.hU_mem _ _)))
    rw [getD0 hV, List.getElem_idxOf, ctx.idxGetD (ctx.hU_mem _ _)]
  have hVAt (k) (hk : k < s) : (ctx.step (sh + k)).v = ctx.eD.getD (mp.getD (T.getD ((k + 1) % s) 0) 0) ctx.hDflt := by
    have hN := ctx.hStepNext ((sh + k) % s) (by rw [ctx.hStpLen]; exact mod_lt _ hsP)
    simp only [ctx.hStpLen, mod_add_mod, Nat.add_assoc] at hN
    exact hN.trans (by simpa [WalkCtx.step, add_mod_mod] using hUAt ((k + 1) % s) (mod_lt _ hsP))
  refine ⟨hTL, hTLt, hUAt, hVAt, fun v hv => ?_⟩
  let z := ctx.eD.getD (mp.getD v 0) ctx.hDflt
  let fSt : Fin s → Bool := fun k => (T.getD k.val 0 == v) || (T.getD ((k.val + 1) % s) 0 == v)
  have hCard : (incidentFaces D z ∩ ddsFaces D).card = (Finset.univ.filter fun k : Fin s => fSt k = true).card := by
    symm; refine card_bij (fun k _ => (ctx.step (sh + k.val)).face)
      (fun k hk => by
        have hF := (Finset.mem_filter.mp hk).2; simp only [fSt, Bool.or_eq_true, beq_iff_eq] at hF
        have ⟨huf, hvf⟩ := ctx.hStepFH ((sh + k.val) % s) (by rw [ctx.hStpLen]; exact mod_lt _ hsP)
        exact mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, hF.elim (fun h => by rwa [hUAt k.val k.isLt, h] at huf) (fun h => by rwa [hVAt k.val k.isLt, h] at hvf)⟩,
          (mem_inter.mp (((dr.st _).ddsF_iff _).mp (getElem_mem _))).2⟩)
      (fun k1 _ k2 _ hE => Fin.ext (mod_add_cancel' k1.isLt k2.isLt (by simpa [ctx.hStpLen] using ctx.hFaceInj _ _ _ _ hE)))
      (fun fc hfc => by
        obtain ⟨t, ht, hFt⟩ := ctx.hFaceSurj fc (mem_inter.mp hfc).2
        let k := (t + s - sh) % s; have hkL := mod_lt (t + s - sh) hsP
        have hM : (sh + k) % s = t := cyc_shift hSh (by rw [← ctx.hStpLen]; exact ht)
        have hzf' : z ∈ ({dr.C.vertex (dr.fin (ctx.stp[t]'ht).off), (ctx.stp[t]'ht).u, (ctx.stp[t]'ht).v} : Finset _) := by
          have hIn : z ∈ (ctx.stp[t]'ht).face.val := by rw [hFt]; exact (Finset.mem_filter.mp (mem_inter.mp hfc).1).2
          change z ∈ ((dr.st _).ddsF[(ctx.stp[t]'ht).r]'(ctx.stp[t]'ht).hrLt).val at hIn
          rwa [(dr.st _).ddsF_verts _ (ctx.stp[t]'ht).hrLt] at hIn
        simp only [mem_insert, Finset.mem_singleton] at hzf'
        have hzN : z ≠ dr.C.vertex (dr.fin (ctx.stp[t]'ht).off) := fun h =>
          disjoint_left.mp (disjoint_shell_deep D) (show z ∈ ShellSites D by rw [h]; exact dr.hS _) (hZMem v hv)
        refine ⟨⟨k, hkL⟩, Finset.mem_filter.mpr ⟨mem_univ _, by
          simp only [fSt, Bool.or_eq_true, beq_iff_eq]
          rcases hzf'.resolve_left hzN with h1 | h2
          · left; exact hZInj (hTLt k hkL) hv ((hUAt k hkL).symm.trans (by simp only [WalkCtx.step, hM]; exact h1.symm))
          · right; exact hZInj (hTLt _ (mod_lt _ hsP)) hv ((hVAt k hkL).symm.trans (by simp only [WalkCtx.step, hM]; exact h2.symm))⟩,
          by simpa [WalkCtx.step, hM] using hFt⟩)
  have hCnt : (Finset.univ.filter fun k : Fin s => T.getD k.val 0 = v).card = T.count v := by
    rw [list_count_eq_filter T v, hTL, ← toFinset_card_of_nodup (nodup_range.filter _)]
    exact card_bij (fun k _ => k.val) (fun k hk => mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_range.mpr k.isLt, beq_iff_eq.mpr (Finset.mem_filter.mp hk).2⟩))
      (fun _ _ _ _ h => Fin.ext h) (fun i hi => let ⟨h1, h2⟩ := List.mem_filter.mp (mem_toFinset.mp hi); ⟨⟨i, mem_range.mp h1⟩, Finset.mem_filter.mpr ⟨mem_univ _, beq_iff_eq.mp h2⟩, rfl⟩)
  have hDisj : Disjoint (Finset.univ.filter fun k : Fin s => T.getD k.val 0 = v) (Finset.univ.filter fun k : Fin s => T.getD ((k.val + 1) % s) 0 = v) :=
    disjoint_left.mpr fun k h1 h2 => ctx.hStepNe _ _ (by
      rw [show ctx.stp[(sh + k.val) % s]'_ = ctx.step (sh + k.val) from rfl, hUAt k.val k.isLt, hVAt k.val k.isLt, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2])
  have hRotC : (Finset.univ.filter fun k : Fin s => T.getD ((k.val + 1) % s) 0 = v).card = (Finset.univ.filter fun k : Fin s => T.getD k.val 0 = v).card :=
    card_bij (fun k _ => ⟨(k.val + 1) % s, mod_lt _ hsP⟩) (fun _ hk => Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      (fun k1 _ k2 _ h => Fin.ext (mod_add_cancel' k1.isLt k2.isLt (by simpa [Nat.add_comm] using congrArg Fin.val h)))
      (fun k hk => ⟨⟨(k.val + s - 1) % s, mod_lt _ hsP⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; rw [mod_pred_succ k.isLt]; exact (Finset.mem_filter.mp hk).2⟩, Fin.ext (mod_pred_succ k.isLt)⟩)
  have hEq2 : deepDdsCount D z = 2 * T.count v := by
    unfold deepDdsCount; rw [hCard, show (Finset.univ.filter fun k : Fin s => fSt k = true) =
      (Finset.univ.filter fun k : Fin s => T.getD k.val 0 = v) ∪ (Finset.univ.filter fun k : Fin s => T.getD ((k.val + 1) % s) 0 = v)
      by ext k; simp [fSt, Bool.or_eq_true, beq_iff_eq], Finset.card_union_of_disjoint hDisj, hRotC, hCnt]; omega
  exact Nat.mul_left_cancel (by decide : 0 < 2) ((deep_dss_run_n2_n3_on_cover D (hZMem v hv)).1.symm.trans hEq2)

private theorem eval_aligned_of_steps {D : RVC} (hT : ResidualTarget D) (hm30 : D.m = 30)
    (dr : RingData D) {d s K' dMin dMax : Nat} (ctx : WalkCtx D dr d s)
    (hD : deepCount D = d) (hCLen : dr.C.length = K') (_hdP : 0 < d) (_hdS : d ≤ s)
    (hDeg : ∀ z ∈ DeepSites D, dMin ≤ siteDegree D z ∧ siteDegree D z ≤ dMax) (noAdj44 : Bool)
    (hNoAdj : noAdj44 = true → ∀ d1 ∈ DeepSites D, ∀ d2 ∈ DeepSites D, VoronoiAdjacent D.center d1 d2 → siteDegree D d1 = 4 → siteDegree D d2 = 4 → False)
    (sh : Nat) (mp T dInt : List Nat) (es : List (Nat × Nat))
    (hSh : sh < s) (hNd : mp.Nodup) (hLn : mp.length = d) (hLt : ∀ x ∈ mp, x < d)
    (hRel : (ctx.W0.drop sh ++ ctx.W0.take sh).map mp.idxOf = T)
    (hDInt : ∀ v < d, dInt.getD v 0 = T.count v + deepDddCount D (ctx.eD.getD (mp.getD v 0) ctx.hDflt))
    (hEdges : ∀ p ∈ es, p.1 < d ∧ p.2 < d ∧ VoronoiAdjacent D.center (ctx.eD.getD (mp.getD p.1 0) ctx.hDflt) (ctx.eD.getD (mp.getD p.2 0) ctx.hDflt))
    {target : List (List Nat)} (hSpecSub : ∀ L ∈ enumWalkHShells d T dInt es K' dMin dMax noAdj44 false, L ∈ target) :
    ∃ (p0 : Nat) (L : List Nat), L.length = K' ∧ (∀ t < K', 3 + (dr.stAt (p0 + t)).ddsF.length = L.getD t 0) ∧ canonHShell L.toArray ∈ target := by
  have hsP := ctx.hsP; have hCP := dr.C.length_pos; have hKP : 0 < K' := hCLen ▸ hCP
  let zOf v := ctx.eD.getD (mp.getD v 0) ctx.hDflt
  have ⟨_, hZMem, _, hZInj, _⟩ := walkCtx_zOf ctx mp hNd hLn hLt
  obtain ⟨hTL, hTLt, hUAt, hVAt, hBr⟩ := walkCtx_stepMatch ctx sh mp T hSh hNd hLn hLt hRel
  let offFn k := (ctx.step k).off; let stAt k := ctx.step (sh + k)
  let p0 := offFn sh; have hp0Lt : p0 < K' := hCLen ▸ (ctx.step sh).hoffLt
  let sOff k := (offFn ((sh + k) % s) + K' - p0) % K'; let sR k := (stAt k).r
  have hOffEq (k) : (stAt k).off = (p0 + sOff k) % K' := by
    have hL : offFn ((sh + k) % s) < K' := hCLen ▸ (ctx.step ((sh + k) % s)).hoffLt
    exact (show (stAt k).off = offFn ((sh + k) % s) by simp [stAt, offFn, WalkCtx.step]).trans (cyc_shift hp0Lt hL).symm
  have hAt {m k : Nat} (hm : m < ctx.stp.length) (hk : k < ctx.stp.length) (he : m = k) : ctx.stp[m]'hm = ctx.stp[k]'hk := by subst he; rfl
  have hOffML (a b) (ha : a < s) (hb : b < s) (hab : a ≤ b) : offFn a ≤ offFn b := by
    rcases eq_or_lt_of_le hab with rfl | hlt; exact le_rfl
    have hM := ctx.hMono a b (ha.trans_eq ctx.hStpLen.symm) (hb.trans_eq ctx.hStpLen.symm) hlt
    have hA : offFn a = (ctx.stp[a]'(ha.trans_eq ctx.hStpLen.symm)).off := congrArg CycleDDSStep.off (hAt _ _ (mod_eq_of_lt ha))
    have hB : offFn b = (ctx.stp[b]'(hb.trans_eq ctx.hStpLen.symm)).off := congrArg CycleDDSStep.off (hAt _ _ (mod_eq_of_lt hb))
    rw [hA, hB]; rcases hM with h | ⟨h, _⟩; exact Nat.le_of_lt h; exact Nat.le_of_eq h
  have h0LtLast : offFn 0 < offFn (s - 1) := by
    refine lt_of_le_of_ne (hOffML 0 (s - 1) hsP (by omega) (by omega)) fun hEq => ?_
    have hSame (t) (ht : t < ctx.stp.length) : (ctx.stp[t]'ht).off = offFn 0 := by
      have htS : t < s := ht.trans_eq ctx.hStpLen
      have h1 := hOffML 0 t hsP htS (Nat.zero_le _); have h2 := hOffML t (s - 1) htS (by omega) (by omega)
      have hT : offFn t = (ctx.stp[t]'ht).off := congrArg CycleDDSStep.off (hAt _ _ (mod_eq_of_lt htS)); omega
    have hSLen : s ≤ (dr.stAt (offFn 0)).ddsF.length := by
      simpa using Fintype.card_le_of_injective (fun t : Fin s =>
        let ht : t.val < ctx.stp.length := t.isLt.trans_eq ctx.hStpLen.symm
        (⟨(ctx.stp[t.val]'ht).r, Nat.lt_of_lt_of_eq (ctx.stp[t.val]'ht).hrLt
          (st_val dr (congrArg dr.fin (hSame t.val ht)) (fun _ x => x.ddsF.length))⟩ : Fin (dr.stAt (offFn 0)).ddsF.length))
        fun t1 t2 hE => Fin.ext (by
          have ht1 := t1.isLt.trans_eq ctx.hStpLen.symm; have ht2 := t2.isLt.trans_eq ctx.hStpLen.symm
          have hoE := (hSame t1.val ht1).trans (hSame t2.val ht2).symm
          have hrE : (ctx.stp[t1.val]'ht1).r = (ctx.stp[t2.val]'ht2).r := congrArg Fin.val hE
          by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> rcases ctx.hMono _ _ _ _ h with hl | ⟨_, hr⟩ <;> omega)
    have hVLe : (dr.stAt (offFn 0)).ddsV.length ≤ d := by
      rw [← toFinset_card_of_nodup (ddsV_nodup (dr.hS _) _), ← hD, ← DeepSites_card]
      exact card_le_card fun z hz => (dr.stAt (offFn 0)).ddsV_mem z (mem_toFinset.mp hz)
    have := (dr.stAt (offFn 0)).hLen; omega
  obtain ⟨tL, htL, hOff0, hOffLt, hM, hPosL, hZeroAfter, hGapEmpty⟩ :=
    cyclic_shift_shape hsP hKP hSh offFn (fun k _ => hCLen ▸ (ctx.step k).hoffLt) hOffML h0LtLast
  let g := gapList s K' sOff
  have hPosAt := (gapList_sum_pos hKP hsP (fun t _ => hOffLt t) hOff0 htL hM hPosL hZeroAfter).2
  have hR0 (k) (_ : k < s) (hNe : sOff ((k + s - 1) % s) ≠ sOff k) : sR k = 0 := by
    let t := (sh + k) % s; let tP := (sh + (k + s - 1) % s) % s
    have htS : t < ctx.stp.length := (mod_lt _ hsP).trans_eq ctx.hStpLen.symm
    have htPS : tP < ctx.stp.length := (mod_lt _ hsP).trans_eq ctx.hStpLen.symm
    have htP_eq : tP = (t + s - 1) % s := by dsimp [tP, t]; rw [add_mod_mod, show (sh + k) % s + s - 1 = (sh + k) % s + (s - 1) by omega, mod_add_mod, show sh + (k + s - 1) = sh + k + (s - 1) by omega]
    have hOffNe : (ctx.stp[tP]'htPS).off ≠ (ctx.stp[t]'htS).off := fun hE => hNe (by
      have h1 : offFn tP = (ctx.stp[tP]'htPS).off := congrArg CycleDDSStep.off (hAt _ _ (mod_eq_of_lt (mod_lt _ hsP)))
      have h2 : offFn t = (ctx.stp[t]'htS).off := congrArg CycleDDSStep.off (hAt _ _ (mod_eq_of_lt (mod_lt _ hsP)))
      change (offFn tP + K' - p0) % K' = (offFn t + K' - p0) % K'; rw [h1, h2, hE])
    by_contra hRne; have hRk : sR k = (ctx.stp[t]'htS).r := by simp [sR, stAt, WalkCtx.step, t]
    obtain ⟨t', ht', hO', hR'⟩ := ctx.hCov (ctx.stp[t]'htS).off (ctx.stp[t]'htS).hoffLt ((ctx.stp[t]'htS).r - 1) (Nat.lt_of_lt_of_le (by omega) (ctx.stp[t]'htS).hrLt.le)
    have ht't := ctx.lexLt ht' htS (Or.inr ⟨hO', by omega⟩)
    by_cases ht0 : t = 0; · omega
    · have htP_v : tP = t - 1 := by rw [htP_eq, show t + s - 1 = (t - 1) + s by omega, add_mod_right, mod_eq_of_lt (by have := mod_lt (sh + k) hsP; omega)]
      rcases eq_or_lt_of_le (show t' ≤ tP by omega) with rfl | hLt; · exact hOffNe hO'
      rcases ctx.hMono t' tP ht' htPS hLt with h1 | ⟨h1, _⟩ <;> rcases ctx.hMono tP t htPS htS (by omega) with h2 | ⟨h2, _⟩ <;> omega
  have hRSucc (k) (_ : k < s) (hEq : sOff k = sOff ((k + 1) % s)) : sR ((k + 1) % s) = sR k + 1 := by
    let t := (sh + k) % s; let tN := (sh + (k + 1) % s) % s
    have htS : t < ctx.stp.length := (mod_lt _ hsP).trans_eq ctx.hStpLen.symm
    have htNS : tN < ctx.stp.length := (mod_lt _ hsP).trans_eq ctx.hStpLen.symm
    have hStT : stAt k = ctx.stp[t]'htS := by simp [stAt, WalkCtx.step, t]
    have hStTN : stAt ((k + 1) % s) = ctx.stp[tN]'htNS := by simp [stAt, WalkCtx.step, tN]
    have htN_eq : tN = (t + 1) % s := by dsimp [tN, t]; rw [add_mod_mod, mod_add_mod, ← Nat.add_assoc]
    have hOffE : (ctx.stp[t]'htS).off = (ctx.stp[tN]'htNS).off := by rw [← hStT, ← hStTN, hOffEq k, hOffEq ((k + 1) % s), hEq]
    have h0L : (ctx.stp[0]'(hsP.trans_eq ctx.hStpLen.symm)).off < (ctx.stp[s - 1]'((show s - 1 < s by omega).trans_eq ctx.hStpLen.symm)).off := by
      simpa [offFn, WalkCtx.step, Nat.zero_mod, mod_eq_of_lt (show s - 1 < s by omega)] using h0LtLast
    have htW : t + 1 < s := by
      by_contra hGe; have htE : t = s - 1 := by have := mod_lt (sh + k) hsP; omega
      have htN0 : tN = 0 := by rw [htN_eq, htE, show s - 1 + 1 = s by omega, Nat.mod_self]
      have h1 : (ctx.stp[t]'htS).off = (ctx.stp[s - 1]'((show s - 1 < s by omega).trans_eq ctx.hStpLen.symm)).off := by simp only [htE]
      have h2 : (ctx.stp[tN]'htNS).off = (ctx.stp[0]'(hsP.trans_eq ctx.hStpLen.symm)).off := by simp only [htN0]
      omega
    have htN_v : tN = t + 1 := by rw [htN_eq, mod_eq_of_lt htW]
    have hRlt := ((ctx.hMono t tN htS htNS (by omega)).resolve_left (by omega)).2
    have hRk : sR k = (ctx.stp[t]'htS).r := congrArg CycleDDSStep.r hStT
    have hRNk : sR ((k + 1) % s) = (ctx.stp[tN]'htNS).r := congrArg CycleDDSStep.r hStTN
    by_contra hNe
    have hrLt : (ctx.stp[t]'htS).r + 1 < (dr.stAt (ctx.stp[t]'htS).off).ddsF.length := by
      have hQ := (ctx.stp[tN]'htNS).hrLt
      have hEQ := st_val dr (congrArg dr.fin hOffE) (fun _ x => x.ddsF.length)
      change (ctx.stp[tN]'htNS).r < (dr.stAt (ctx.stp[tN]'htNS).off).ddsF.length at hQ
      change (dr.stAt (ctx.stp[t]'htS).off).ddsF.length = (dr.stAt (ctx.stp[tN]'htNS).off).ddsF.length at hEQ
      rw [← hEQ] at hQ; omega
    obtain ⟨t', ht', hO', hR'⟩ := ctx.hCov (ctx.stp[t]'htS).off (ctx.stp[t]'htS).hoffLt ((ctx.stp[t]'htS).r + 1) hrLt
    have := ctx.lexLt htS ht' (Or.inr ⟨hO'.symm, by omega⟩); have := ctx.lexLt ht' htNS (Or.inr ⟨hO'.trans hOffE, by omega⟩); omega
  have hRunNoDup (k) (hk : k < s) (m) (hm : m ≤ sR k) (j) (hj : j < s) (hJO : sOff j = sOff k) (hJR : sR j = m) : T.getD j 0 ≠ T.getD ((k + 1) % s) 0 := fun hEq => by
    have hZ := (hUAt j hj).trans ((congrArg zOf hEq).trans (hVAt k hk).symm)
    have hOE : (stAt j).off = (stAt k).off := by rw [hOffEq j, hOffEq k, hJO]
    have hrK : (stAt k).r < (dr.stAt (stAt k).off).ddsF.length := (stAt k).hrLt
    have hEqIdx := (List.Nodup.getElem_inj_iff (ddsV_nodup (dr.hS _) (dr.stAt (stAt k).off))).mp
      ((step_u_eq (stAt j) hOE hJR (by have : m ≤ (stAt k).r := hm; omega)).symm.trans (hZ.trans (step_v_eq (stAt k) rfl rfl hrK)))
    have : m ≤ (stAt k).r := hm; omega
  have hSeesEq (v) (hv : v < d) : ((List.range K').filter (compShellSees T g K' v)).length = shellNeighborDegree D (zOf v) := by
    have hImg := deep_shell_neighbors_eq_ddsV_image D hT hm30 dr.C dr.hImgDS dr.st dr.hNext dr.hPrev (hZMem v hv)
    unfold shellNeighborDegree; rw [hImg, Finset.card_image_of_injective _ dr.C.vertex_injective]
    have hIff (i) (hi : i < K') : compShellSees T g K' v i = true ↔ zOf v ∈ (dr.stAt (p0 + i)).ddsV := by
      let idxI := dr.fin (p0 + i); have hImod : idxI.val = (p0 + i) % K' := by simp [idxI, hCLen]
      constructor
      · intro hSe; unfold compShellSees at hSe; simp only [hTL, any_eq_true, mem_range, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hSe
        obtain ⟨t, ht, hCase⟩ := hSe; rw [hPosAt t ht] at hCase
        rcases hCase with ⟨hPi, hUV⟩ | ⟨hVv, step, hSt, hStP, hStI⟩
        · have hV := st_iff dr (show dr.fin (p0 + i) = dr.fin (stAt t).off from Fin.ext (by
            simp only [Nat.zero_add, hCLen]; rw [hOffEq t, ← hPi, Nat.mod_mod])) (fun _ x => zOf v ∈ x.ddsV)
          refine hV.mpr ?_; rcases hUV with h1 | h2
          · rw [show zOf v = (stAt t).u from (hUAt t ht).trans (congrArg zOf h1) |>.symm]; exact getElem_mem (cycleDDSStep_idx_lt (stAt t)).1
          · rw [show zOf v = (stAt t).v from (hVAt t ht).trans (congrArg zOf h2) |>.symm]; exact getElem_mem (cycleDDSStep_idx_lt (stAt t)).2
        · have hR_end : (stAt t).r + 1 = (dr.stAt (stAt t).off).ddsF.length := by
            by_contra hne; have hrN : (stAt t).r + 1 < (dr.stAt (stAt t).off).ddsF.length := by have := (stAt t).hrLt; change (stAt t).r < (dr.stAt (stAt t).off).ddsF.length at this; omega
            obtain ⟨t', ht', hO', hR'⟩ := ctx.hCov (stAt t).off (stAt t).hoffLt ((stAt t).r + 1) hrN
            have hTlt : (sh + t) % s < ctx.stp.length := (mod_lt _ hsP).trans_eq ctx.hStpLen.symm
            have hStEq : stAt t = ctx.stp[(sh + t) % s]'hTlt := rfl
            have hLT := ctx.lexLt hTlt ht' (Or.inr ⟨by rw [← hStEq]; exact hO'.symm, by rw [← hStEq, hR']; exact Nat.lt_succ_self _⟩)
            have hW : (sh + t) % s + 1 < s := by have := ht'.trans_eq ctx.hStpLen; omega
            have hEqT : t' = (sh + t) % s + 1 := by
              by_contra hN'; have hS1 : (sh + t) % s + 1 < ctx.stp.length := hW.trans_eq ctx.hStpLen.symm
              have hM1 := ctx.hMono _ _ hTlt hS1 (by omega); have hM2 := ctx.hMono _ _ hS1 ht' (by omega)
              rw [← hStEq] at hM1; rw [hO', hR'] at hM2
              rcases hM1 with h1 | ⟨h1, h2⟩ <;> rcases hM2 with h3 | ⟨h3, h4⟩ <;> omega
            have hM' : (sh + (t + 1) % s) % s = t' := by
              rw [hEqT, add_mod_mod, show sh + (t + 1) = (sh + t) + 1 by omega, ← Nat.mod_add_mod (sh + t) s 1, mod_eq_of_lt hW]
            have hOEq : sOff ((t + 1) % s) = sOff t := by
              have h1 : offFn ((sh + (t + 1) % s) % s) = (ctx.stp[t']'ht').off := congrArg CycleDDSStep.off (hAt _ _ ((congrArg (· % s) hM').trans (mod_eq_of_lt (ht'.trans_eq ctx.hStpLen))))
              have h2 : offFn ((sh + t) % s) = (ctx.stp[(sh + t) % s]'hTlt).off := congrArg CycleDDSStep.off (hAt _ _ (mod_eq_of_lt (mod_lt _ hsP)))
              change (offFn ((sh + (t + 1) % s) % s) + K' - p0) % K' = (offFn ((sh + t) % s) + K' - p0) % K'; rw [h1, h2, hO', ← hStEq]
            rw [gapList_at t ht (hOffLt t) (hOffLt _), hOEq, ite_eq_left le_rfl] at hSt; omega
          have hEnd : ((stAt t).off + step) % dr.C.length = idxI.val := by
            rw [hImod, hCLen, hOffEq t, mod_add_mod, Nat.add_assoc, ← add_mod_mod p0 (sOff t + step), hStI]
          have hMin (j) (hj1 : 0 < j) (hj2 : j < step) : (dr.stAt ((stAt t).off + j)).ddsF.length = 0 := by
            by_contra hNZ
            obtain ⟨k1, hk1, hO1, _⟩ := ctx.covSh hSh (mod_lt _ hCP) (by rw [st_val dr (dr.fin_eq (Nat.mod_mod _ _)) (fun _ x => x.ddsF.length)]; exact Nat.pos_of_ne_zero hNZ)
            have hGapLt : g.getD t 0 ≤ K' := by
              rw [gapList_at t ht (hOffLt t) (hOffLt _)]
              have h1 : sOff t < K' := hOffLt t; have h2 : sOff ((t + 1) % s) < K' := hOffLt _
              split_ifs <;> omega
            have hJlt : j < g.getD t 0 := by omega
            exact hGapEmpty t ht j hj1 hJlt k1 hk1 (mod_add_cancel' (hOffLt k1) (mod_lt _ hKP) (by
              have hO := hOffEq k1; rw [hO1, hOffEq t, hCLen, mod_add_mod, Nat.add_assoc] at hO
              dsimp only [sOff] at hO ⊢
              exact hO.symm.trans (Nat.add_mod_mod p0 _ K').symm))
          have hCh : (dr.stAt (stAt t).off).vR = (dr.st idxI).vL := (zero_chain_vRL dr (stAt t).off step hMin (of_decide_eq_true hStP)).trans
            (st_val dr (Fin.ext (by simp [hEnd])) (fun _ x => x.vL))
          have hVeq : zOf v = (dr.st idxI).vL := by
            rw [show zOf v = (stAt t).v from (hVAt t ht).trans (congrArg zOf hVv) |>.symm, step_v_vR (stAt t) rfl hR_end, hCh]
          rw [hVeq]; have hh := (dr.st idxI).ddsV_head; have hpV : 0 < (dr.st idxI).ddsV.length := by rw [(dr.st idxI).hLen]; omega
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpV] at hh; rw [← Option.some.inj hh]; exact getElem_mem hpV
      · intro hzIn; unfold compShellSees; simp only [hTL, any_eq_true, mem_range, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        by_cases h0 : (dr.st idxI).ddsF.length = 0
        · obtain ⟨kM, hkP, _, hkNZ, hEnd, hMin, hVL⟩ := prev_pos_ddsF dr h0 (a0 := dr.fin (stAt 0).off) (List.length_pos_of_mem (getElem_mem (stAt 0).hrLt))
          let a := (idxI.val + dr.C.length - kM) % dr.C.length
          obtain ⟨t, htLt, hA_off, hR_t⟩ := ctx.covSh hSh (mod_lt _ hCP) (r := (dr.stAt a).ddsF.length - 1) (show (dr.stAt a).ddsF.length - 1 < (dr.stAt a).ddsF.length by change 0 < (dr.stAt a).ddsF.length at hkNZ; omega)
          have hzL : zOf v = (dr.st idxI).vL := by
            obtain ⟨r, hr, hRE⟩ := List.getElem_of_mem hzIn
            have hr0 : r = 0 := by have hL := (dr.st idxI).hLen; rw [h0] at hL; rw [hL] at hr; omega
            have hr' : 0 < (dr.st idxI).ddsV.length := hr0 ▸ hr
            have hh := (dr.st idxI).ddsV_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hr'] at hh
            exact hRE.symm.trans ((by congr 1 : (dr.st idxI).ddsV[r]'hr = (dr.st idxI).ddsV[0]'hr').trans (Option.some.inj hh))
          have hVt : (stAt t).v = zOf v := by
            rw [hzL, ← hVL]
            have hPosA : 0 < (dr.stAt a).ddsF.length := hkNZ
            exact step_v_vR (stAt t) hA_off (by rw [hR_t]; exact Nat.sub_add_cancel hPosA)
          have hNoHit (j) (h1 : 0 < j) (h2 : j ≤ kM) : sOff ((t + 1) % s) ≠ (sOff t + j) % K' := fun hEq => by
            have hE : (stAt ((t + 1) % s)).off = (a + j) % dr.C.length := by
              rw [hCLen, hOffEq _, hEq, add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod (p0 + sOff t) K' j, ← hOffEq t, hA_off]
            have hPos' : 0 < (dr.stAt (a + j)).ddsF.length := by
              have hFL := st_val dr (dr.fin_eq (show (stAt ((t + 1) % s)).off % dr.C.length = (a + j) % dr.C.length by rw [hE, Nat.mod_mod])) (fun _ x => x.ddsF.length)
              change (dr.stAt (stAt ((t + 1) % s)).off).ddsF.length = (dr.stAt (a + j)).ddsF.length at hFL
              rw [← hFL]; exact Nat.zero_lt_of_lt (stAt ((t + 1) % s)).hrLt
            rcases eq_or_lt_of_le h2 with rfl | hlt
            · rw [st_val dr (show dr.fin (a + j) = idxI from Fin.ext (show (0 + (a + j)) % dr.C.length = idxI.val by rw [Nat.zero_add, hEnd])) (fun _ x => x.ddsF.length)] at hPos'; omega
            · rw [hMin j h1 hlt] at hPos'; omega
          have hKM_lt : kM < g.getD t 0 := by
            rw [gapList_at t htLt (hOffLt t) (hOffLt _)]; have hO1 : sOff t < K' := hOffLt t; have hO2 : sOff ((t + 1) % s) < K' := hOffLt _
            by_contra hGe; push Not at hGe; split_ifs at hGe
            · exact hNoHit (sOff ((t + 1) % s) - sOff t) (by
                by_contra hZ; have hEq : sOff ((t + 1) % s) = sOff t := by omega
                have hOE : (stAt ((t + 1) % s)).off = a := by rw [hOffEq ((t + 1) % s), hEq, ← hOffEq t, hA_off]
                let tR := (sh + t) % s; have htR : tR < ctx.stp.length := (mod_lt _ hsP).trans_eq ctx.hStpLen.symm
                have hNE' : (ctx.step (tR + 1)).off = a := by
                  simpa [stAt, WalkCtx.step, show (sh + (t + 1) % s) % s = (tR + 1) % s by dsimp [tR]; rw [add_mod_mod, mod_add_mod, Nat.add_assoc]] using hOE
                by_cases hW' : tR + 1 < s
                · have hS1 : tR + 1 < ctx.stp.length := hW'.trans_eq ctx.hStpLen.symm
                  have hA0 : (ctx.stp[tR]'htR).off = a := by simpa [stAt, WalkCtx.step, tR] using hA_off
                  have hA1 : (ctx.stp[tR + 1]'hS1).off = a := by simpa [WalkCtx.step, mod_eq_of_lt hW'] using hNE'
                  have hR0' : (ctx.stp[tR]'htR).r = (dr.stAt a).ddsF.length - 1 := by simpa [stAt, WalkCtx.step, tR] using hR_t
                  have hRL := ((ctx.hMono tR (tR + 1) htR hS1 (by omega)).resolve_left (by omega)).2
                  have hB : (ctx.stp[tR + 1]'hS1).r < (dr.stAt a).ddsF.length :=
                    Nat.lt_of_lt_of_eq (ctx.stp[tR + 1]'hS1).hrLt (st_val dr (congrArg dr.fin hA1) (fun _ x => x.ddsF.length))
                  omega
                · have htE : tR = s - 1 := by have := mod_lt (sh + t) hsP; omega
                  have h0O : offFn 0 = a := by dsimp [offFn]; rw [htE, show s - 1 + 1 = s by omega] at hNE'; simpa [WalkCtx.step] using hNE'
                  have hLO : offFn (s - 1) = a := by dsimp [offFn]; rw [← htE]; simpa [stAt, WalkCtx.step, tR] using hA_off
                  omega) (by omega) (by rw [show sOff t + (sOff ((t + 1) % s) - sOff t) = sOff ((t + 1) % s) by omega, mod_eq_of_lt hO2])
            · exact hNoHit (sOff ((t + 1) % s) + K' - sOff t) (by omega) (by omega)
                (by rw [show sOff t + (sOff ((t + 1) % s) + K' - sOff t) = sOff ((t + 1) % s) + K' by omega, add_mod_right, mod_eq_of_lt hO2])
          exact ⟨t, htLt, Or.inr ⟨hZInj (hTLt _ (mod_lt _ hsP)) hv ((hVAt t htLt).symm.trans hVt), kM, hKM_lt, decide_eq_true hkP,
            by rw [hPosAt t htLt]; exact mod_add_cancel' (mod_lt _ hKP) hi (calc
              (p0 + (sOff t + kM) % K') % K' = (p0 + (sOff t + kM)) % K' := Nat.add_mod_mod p0 (sOff t + kM) K'
              _ = ((p0 + sOff t) % K' + kM) % K' := by rw [← Nat.add_assoc, Nat.mod_add_mod]
              _ = ((stAt t).off + kM) % K' := by rw [← hOffEq t]
              _ = (a + kM) % dr.C.length := by rw [hA_off, ← hCLen]
              _ = (p0 + i) % K' := hEnd.trans hImod)⟩⟩
        · obtain ⟨r, hr, hrE⟩ := List.getElem_of_mem hzIn; have hI := dr.fin_lt idxI.isLt
          have hFL : (dr.stAt idxI.val).ddsF.length = (dr.st idxI).ddsF.length := st_val dr hI (fun _ x => x.ddsF.length)
          have hG {rr : Nat} (h1 : rr < (dr.stAt idxI.val).ddsV.length) (h2 : rr < (dr.st idxI).ddsV.length) :
              (dr.stAt idxI.val).ddsV[rr]'h1 = (dr.st idxI).ddsV[rr]'h2 := by
            have : ∀ (j : Fin dr.C.length) (hj : j = idxI) (ha : rr < (dr.st j).ddsV.length), (dr.st j).ddsV[rr]'ha = (dr.st idxI).ddsV[rr]'h2 := by rintro _ rfl _; rfl
            exact this _ hI _
          by_cases hlt : r < (dr.st idxI).ddsF.length
          · obtain ⟨t, htLt, hO_t, hR_t⟩ := ctx.covSh hSh idxI.isLt (hFL.symm ▸ hlt)
            refine ⟨t, htLt, Or.inl ⟨by rw [hPosAt t htLt]; exact mod_add_cancel' (hOffLt t) hi (by rw [← hOffEq t, hO_t, hImod]), ?_⟩⟩
            exact Or.inl (hZInj (hTLt t htLt) hv ((hUAt t htLt).symm.trans ((step_u_eq (stAt t) hO_t hR_t (hFL.symm ▸ hlt)).trans ((hG _ hr).trans hrE))))
          · have hPosI : 0 < (dr.st idxI).ddsF.length := Nat.pos_of_ne_zero h0
            have hr' : r < (dr.st idxI).ddsV.length := hr
            have hL := (dr.st idxI).hLen; rw [hL] at hr
            have hrM : r - 1 < (dr.st idxI).ddsF.length := by omega
            obtain ⟨t, htLt, hO_t, hR_t⟩ := ctx.covSh hSh idxI.isLt (hFL.symm ▸ hrM)
            refine ⟨t, htLt, Or.inl ⟨by rw [hPosAt t htLt]; exact mod_add_cancel' (hOffLt t) hi (by rw [← hOffEq t, hO_t, hImod]), ?_⟩⟩
            have hAdd : r - 1 + 1 = r := by omega
            have hG2 : (dr.stAt idxI.val).ddsV[r - 1 + 1]'(by rw [hAdd, st_val dr hI (fun _ x => x.ddsV.length)]; exact hr') = (dr.st idxI).ddsV[r]'hr' :=
              (by congr 1 : (dr.stAt idxI.val).ddsV[r - 1 + 1]'_ = (dr.stAt idxI.val).ddsV[r]'(by rw [st_val dr hI (fun _ x => x.ddsV.length)]; exact hr')).trans (hG _ hr')
            exact Or.inr (hZInj (hTLt _ (mod_lt _ hsP)) hv ((hVAt t htLt).symm.trans ((step_v_eq (stAt t) hO_t hR_t (hFL.symm ▸ hrM)).trans (hG2.trans hrE))))
    rw [← toFinset_card_of_nodup (nodup_range.filter _)]
    exact card_bij (fun i _ => dr.fin (p0 + i))
      (fun i hi => let ⟨hr, hf⟩ := List.mem_filter.mp (mem_toFinset.mp hi); Finset.mem_filter.mpr ⟨mem_univ _, (hIff i (mem_range.mp hr)).mp hf⟩)
      (fun _ h1 _ h2 hE => mod_add_cancel' (hCLen ▸ mem_range.mp (List.mem_filter.mp (mem_toFinset.mp h1)).1)
        (hCLen ▸ mem_range.mp (List.mem_filter.mp (mem_toFinset.mp h2)).1) (by simpa using congrArg Fin.val hE))
      (fun idx hidx => let i := (idx.val + K' - p0) % K'; have hiL := mod_lt (idx.val + K' - p0) hKP
        have hEqIdx : dr.fin (p0 + i) = idx := Fin.ext (by simp only [Nat.zero_add]; exact (congrArg (fun m => (p0 + i) % m) hCLen).trans (cyc_shift hp0Lt (hCLen ▸ idx.isLt)))
        ⟨i, mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_range.mpr hiL, (hIff i hiL).mpr ((st_iff dr hEqIdx (fun _ x => zOf v ∈ x.ddsV)).mpr (Finset.mem_filter.mp hidx).2)⟩), hEqIdx⟩)
  have hDegEq (v) (hv : v < d) : dInt.getD v 0 + ((List.range K').filter (compShellSees T g K' v)).length = siteDegree D (zOf v) := by
    rw [hDInt v hv, hSeesEq v hv]; change List.count v T + deepDddCount D (zOf v) + shellNeighborDegree D (zOf v) = siteDegree D (zOf v)
    have hBrV : deepBranchCount D (zOf v) = List.count v T := hBr v hv
    rw [← hBrV]
    have h1 := (deep_dss_run_n2_n3_on_cover D (hZMem v hv)).2.1; have h2 := (deep_site_degree_split D (hZMem v hv)).2
    have h1' : deepDegree D (zOf v) = deepDddCount D (zOf v) + deepBranchCount D (zOf v) := by
      change deepDegree D (zOf v) = _ at h1; exact h1
    change siteDegree D (zOf v) = deepDegree D (zOf v) + shellNeighborDegree D (zOf v) at h2; omega
  obtain ⟨hgMem, hPosEq, hEval⟩ := evalWalkComp_some hKP hsP hTL sOff sR (fun t _ => hOffLt t) hOff0 htL hM hPosL hZeroAfter hR0 hRSucc hRunNoDup
    (fun v hv => by rw [hDegEq v hv]; exact hDeg _ (hZMem v hv))
    (fun hA p hp => by obtain ⟨hp1, hp2, hadj⟩ := hEdges p hp; rw [hDegEq p.1 hp1, hDegEq p.2 hp2]
                       cases hB : (siteDegree D (zOf p.1) == 4 && siteDegree D (zOf p.2) == 4) with | false => rfl | true =>
                         simp only [Bool.and_eq_true, beq_iff_eq] at hB; exact (hNoAdj hA _ (hZMem p.1 hp1) _ (hZMem p.2 hp2) hadj hB.1 hB.2).elim)
  have hArrSz := compHArray_size g K'
  refine ⟨p0, (compHArray g K').toList, by simp [hArrSz], fun i hi => ?_,
    by rw [Array.toArray_toList]; exact hSpecSub _ (by unfold enumWalkHShells; rw [mem_eraseDups, List.mem_filterMap]; exact ⟨g, hTL.symm ▸ hgMem, hEval⟩)⟩
  rw [getD0 (by simp [hArrSz]; exact hi), Array.getElem_toList,
      show (compHArray g K')[i]'(by omega) = (compHArray g K').getD i 0 by simp [Array.getD, hArrSz, hi], compHArray_getD hKP hi]
  congr 1; rw [show g.length = s by simp [g, gapList], ← toFinset_card_of_nodup (nodup_range.filter _), ← toFinset_card_of_nodup (dr.stAt (p0 + i)).ddsF_nodup]
  let fIdx (fc : D.Face) : Nat := if h : fc ∈ ddsFaces D then (Classical.choose (ctx.hFaceSurj fc h) + s - sh) % s else 0
  have hFSpec {fc} (hfc : fc ∈ ddsFaces D) : (stAt (fIdx fc)).face = fc := by
    have hSp := Classical.choose_spec (ctx.hFaceSurj fc hfc)
    have hM : (sh + fIdx fc) % s = Classical.choose (ctx.hFaceSurj fc hfc) := by
      simp only [fIdx, hfc, ↓reduceDIte]; exact cyc_shift hSh (hSp.1.trans_eq ctx.hStpLen)
    simpa [stAt, WalkCtx.step, hM] using hSp.2
  refine card_bij (fun fc _ => fIdx fc)
    (fun fc hfc => by
      have hM := mem_toFinset.mp hfc; have hDds := (mem_inter.mp (((dr.stAt (p0 + i)).ddsF_iff fc).mp hM)).2
      have hM2 : fc ∈ (dr.stAt (stAt (fIdx fc)).off).ddsF := by
        have hF := hFSpec hDds; have hG := getElem_mem (stAt (fIdx fc)).hrLt
        change (stAt (fIdx fc)).face ∈ _ at hG; rwa [hF] at hG
      obtain ⟨_, _, hU⟩ := dr.hDdsUniq fc hDds
      have hO : (stAt (fIdx fc)).off = (p0 + i) % K' := by
        have hv := congrArg Fin.val ((hU _ hM2).trans (hU _ hM).symm)
        have h1 : (dr.fin (stAt (fIdx fc)).off).val = (stAt (fIdx fc)).off := by simp [mod_eq_of_lt (stAt (fIdx fc)).hoffLt]
        have h2 : (dr.fin (p0 + i)).val = (p0 + i) % K' := by simp [hCLen]
        rw [h1, h2] at hv; exact hv
      have hLtK : fIdx fc < s := by simp only [fIdx, hDds, ↓reduceDIte]; exact mod_lt _ hsP
      exact mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_range.mpr hLtK, beq_iff_eq.mpr (by rw [hPosEq _ hLtK]; exact mod_add_cancel' (hOffLt _) hi (by rw [← hOffEq _, hO]))⟩))
    (fun fc1 h1 fc2 h2 hEq => by
      have d1 := (mem_inter.mp (((dr.stAt (p0 + i)).ddsF_iff fc1).mp (mem_toFinset.mp h1))).2
      have d2 := (mem_inter.mp (((dr.stAt (p0 + i)).ddsF_iff fc2).mp (mem_toFinset.mp h2))).2
      rw [← hFSpec d1, ← hFSpec d2, congrArg (fun k => (stAt k).face) hEq])
    (fun k hk => by
      obtain ⟨hkR, hkP⟩ := List.mem_filter.mp (mem_toFinset.mp hk); have hkL := mem_range.mp hkR
      have hPi : sOff k = i := by rw [hPosEq k hkL] at hkP; exact beq_iff_eq.mp hkP
      have hDds := (mem_inter.mp (((dr.st _).ddsF_iff _).mp (getElem_mem (stAt k).hrLt))).2
      have hFinEq : dr.fin (stAt k).off = dr.fin (p0 + i) := Fin.ext (by simp [hCLen, hOffEq k, hPi])
      refine ⟨(stAt k).face, mem_toFinset.mpr ((st_iff dr hFinEq (fun _ x => (stAt k).face ∈ x.ddsF)).mp (getElem_mem (stAt k).hrLt)), ?_⟩
      have hSp := Classical.choose_spec (ctx.hFaceSurj (stAt k).face hDds)
      have hEqT := ctx.hFaceInj _ _ hSp.1 (by rw [ctx.hStpLen]; exact mod_lt _ hsP) hSp.2
      change (if h : (stAt k).face ∈ ddsFaces D then (Classical.choose (ctx.hFaceSurj (stAt k).face h) + s - sh) % s else 0) = k
      split_ifs with hD
      · rw [hEqT, show (sh + k) % s + s - sh = (sh + k) % s + (s - sh) by omega, Nat.mod_add_mod, show sh + k + (s - sh) = k + s by omega, add_mod_right, mod_eq_of_lt hkL]
      · exact (hD hDds).elim)

private lemma dds_step_of_face {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s)
    {fc : D.Face} {a b : Fin D.m} (hfc : fc ∈ ddsFaces D) (haD : a ∈ DeepSites D) (hbD : b ∈ DeepSites D) (hab : a ≠ b) (haf : a ∈ fc.val) (hbf : b ∈ fc.val) :
    ∃ t, ∃ (ht : t < ctx.stp.length), (ctx.stp[t]'ht).face = fc ∧ ((b, a) ∈ directedEdges (positiveTriangle fc) → (ctx.stp[t]'ht).u = a ∧ (ctx.stp[t]'ht).v = b) := by
  obtain ⟨t, ht, hFt⟩ := ctx.hFaceSurj fc hfc; refine ⟨t, ht, hFt, fun hDir => ?_⟩
  let shV := dr.C.vertex (dr.fin (ctx.stp[t]'ht).off)
  have hShMem : shV ∈ fc.val := by
    rw [← hFt]; change shV ∈ ((dr.st _).ddsF[(ctx.stp[t]'ht).r]'(ctx.stp[t]'ht).hrLt).val
    rw [(dr.st _).ddsF_verts _ (ctx.stp[t]'ht).hrLt]; exact Finset.mem_insert_self _ _
  have hC2 : (fc.val \ {shV}).card = 2 := by rw [card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hShMem), fc.card, card_singleton]
  have hSub {x y : Fin D.m} (hx : x ∈ DeepSites D) (hy : y ∈ DeepSites D) (hxy : x ≠ y) (hxf : x ∈ fc.val) (hyf : y ∈ fc.val) : ({x, y} : Finset _) = fc.val \ {shV} :=
    eq_of_subset_of_card_le (fun w hw => by
      simp only [mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl|rfl
      · exact mem_sdiff.mpr ⟨hxf, by simp only [Finset.mem_singleton]; exact fun h => disjoint_left.mp (disjoint_shell_deep D) (dr.hS _) (h ▸ hx)⟩
      · exact mem_sdiff.mpr ⟨hyf, by simp only [Finset.mem_singleton]; exact fun h => disjoint_left.mp (disjoint_shell_deep D) (dr.hS _) (h ▸ hy)⟩) (by rw [hC2, card_pair hxy])
  have hS : ({(ctx.stp[t]'ht).u, (ctx.stp[t]'ht).v} : Finset _) = {a, b} :=
    (hSub (ctx.hU_mem t ht) (ctx.hV_mem t ht) (ctx.hStepNe t ht) (hFt ▸ (ctx.hStepFH t ht).1) (hFt ▸ (ctx.hStepFH t ht).2)).trans (hSub haD hbD hab haf hbf).symm
  have h1 : (ctx.stp[t]'ht).u ∈ ({a, b} : Finset _) := by rw [← hS]; simp
  have h2 : (ctx.stp[t]'ht).v ∈ ({a, b} : Finset _) := by rw [← hS]; simp
  simp only [mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact (ctx.hStepNe t ht (h1.trans h2.symm)).elim
  · exact ⟨h1, h2⟩
  · exact (positive_no_reverse D.normalizedCover _ hDir (by rw [← hFt, ← h1, ← h2]; exact ctx.hStepDir t ht)).elim
  · exact (ctx.hStepNe t ht (h1.trans h2.symm)).elim

private lemma dirRev_not_mem_iff {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s)
    (hIdxInj : ∀ {a b}, a ∈ DeepSites D → b ∈ DeepSites D → ctx.eD.idxOf a = ctx.eD.idxOf b → a = b) (t : Nat) (ht : t < ctx.stp.length) :
    (ctx.eD.idxOf (ctx.stp[t]'ht).v, ctx.eD.idxOf (ctx.stp[t]'ht).u) ∉ walkDirEdges ctx.W0 ↔
      ∃ fc2 ∈ dddFaces D, (ctx.stp[t]'ht).u ∈ fc2.val ∧ (ctx.stp[t]'ht).v ∈ fc2.val := by
  have hsP := ctx.hsP; have ⟨huF, hvF⟩ := ctx.hStepFH t ht
  obtain ⟨fc2, hne, hu2, hv2, hCls, hUniq⟩ := second_face_deep (ctx.stp[t]'ht).face (ctx.hU_mem t ht) (ctx.hV_mem t ht) (ctx.hStepNe t ht) huF hvF
  have hDir2 := ((directed_or_swap_iff _ (positiveTriangle fc2) (positiveTriangle_valid D.normalizedCover fc2) _ _).mpr
    ⟨ctx.hStepNe t ht, (positiveTriangle_vertices fc2) ▸ hu2, (positiveTriangle_vertices fc2) ▸ hv2⟩).resolve_right
    fun hR => hne (directed_edge_unique D.normalizedCover _ _ _ hR (ctx.hStepDir t ht))
  refine ⟨fun hNot => hCls.elim (fun hDds => by
      obtain ⟨t2, ht2, _, hUV⟩ := dds_step_of_face ctx hDds (ctx.hV_mem t ht) (ctx.hU_mem t ht) (ctx.hStepNe t ht).symm hv2 hu2
      have ⟨hU2, hV2⟩ := hUV hDir2; exfalso; apply hNot
      exact mem_map.mpr ⟨t2, mem_range.mpr (by rw [ctx.hW0Len, ← ctx.hStpLen]; exact ht2), by
        rw [ctx.hW0Len, ctx.hW0At t2 (by rw [← ctx.hStpLen]; exact ht2), ctx.hW0At ((t2 + 1) % s) (mod_lt _ hsP)]
        have hN2 := ctx.hStepNext t2 ht2; simp only [ctx.hStpLen] at hN2; exact Prod.ext (by rw [hU2]) (by rw [← hN2, hV2])⟩)
    (fun hDdd => ⟨fc2, hDdd, hu2, hv2⟩),
    fun ⟨fc3, hfc3, hu3, hv3⟩ hMem => by
      obtain ⟨t2, ht2R, hEq⟩ := mem_map.mp hMem; have ht2L : t2 < s := by simpa [ctx.hW0Len] using mem_range.mp ht2R
      rw [ctx.hW0Len, ctx.hW0At t2 ht2L, ctx.hW0At ((t2 + 1) % s) (mod_lt _ hsP)] at hEq
      have ht2S : t2 < ctx.stp.length := ht2L.trans_eq ctx.hStpLen.symm
      have hN2 := ctx.hStepNext t2 ht2S; simp only [ctx.hStpLen] at hN2
      have hU2 := hIdxInj (ctx.hU_mem _ _) (ctx.hV_mem _ _) (congrArg Prod.fst hEq)
      have hV2 := hN2.trans (hIdxInj (ctx.hU_mem _ _) (ctx.hU_mem _ _) (congrArg Prod.snd hEq))
      have ⟨huF2, hvF2⟩ := ctx.hStepFH t2 ht2S; rw [hU2] at huF2; rw [hV2] at hvF2
      rcases hUniq _ hvF2 huF2 with hE1 | hE2
      · exact positive_no_reverse D.normalizedCover _ (ctx.hStepDir t ht) (by have hD2 := ctx.hStepDir t2 ht2S; rw [hE1, hU2, hV2] at hD2; exact hD2)
      · have hNoEq (g1 g2 : D.Face) (h1 : g1 ∈ dddFaces D) (h2 : g2 ∈ ddsFaces D) (he : g1 = g2) : False := by
          have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; rw [he] at c1; omega
        have h23 := (hUniq fc3 hu3 hv3).resolve_left fun hE => hNoEq _ _ hfc3 (mem_inter.mp (((dr.st _).ddsF_iff _).mp (getElem_mem (ctx.stp[t]'ht).hrLt))).2 hE
        exact hNoEq _ _ hfc3 (mem_inter.mp (((dr.st _).ddsF_iff _).mp (getElem_mem (ctx.stp[t2]'ht2S).hrLt))).2 (h23.trans hE2.symm)⟩

private theorem ddd_classify_of_steps {D : RVC} {dr : RingData D} {d s f : Nat}
    (ctx : WalkCtx D dr d s) (hF : (dddFaces D).card = f) (hFLe3 : f ≤ 3)
    (hIdxInj : ∀ {a b}, a ∈ DeepSites D → b ∈ DeepSites D → ctx.eD.idxOf a = ctx.eD.idxOf b → a = b)
    (sh : Nat) (mp T : List Nat) (hSh : sh < s) (hNd : mp.Nodup) (hLn : mp.length = d) (hLt : ∀ x ∈ mp, x < d)
    (hRel : (ctx.W0.drop sh ++ ctx.W0.take sh).map mp.idxOf = T)
    (expected : List (List Nat × List (Nat × Nat))) (hChk : checkDDDCoversMatch d f T expected = true) :
    ∃ p ∈ expected, (∀ v < d, deepDddCount D (ctx.eD.getD (mp.getD v 0) ctx.hDflt) = p.1.getD v 0) ∧
      (∀ e ∈ p.2, e.1 < d ∧ e.2 < d ∧ VoronoiAdjacent D.center (ctx.eD.getD (mp.getD e.1 0) ctx.hDflt) (ctx.eD.getD (mp.getD e.2 0) ctx.hDflt)) := by
  have hsP := ctx.hsP; let zOf v := ctx.eD.getD (mp.getD v 0) ctx.hDflt
  have ⟨hMpS, hZMem, _, hZInj, hZSurj⟩ := walkCtx_zOf ctx mp hNd hLn hLt
  obtain ⟨hTL, hTLt, hUAt, hVAt, _⟩ := walkCtx_stepMatch ctx sh mp T hSh hNd hLn hLt hRel
  let vOf (z : Fin D.m) : Nat := mp.idxOf (ctx.eD.idxOf z)
  let triOf (fc : D.Face) : Nat × Nat × Nat :=
    if h : ∃ a b c, fc.val = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
    then sortTriple (vOf h.choose) (vOf h.choose_spec.choose) (vOf h.choose_spec.choose_spec.choose) else (0, 0, 0)
  have hTriProps (fc : D.Face) (hfc : fc ∈ dddFaces D) : triOf fc ∈ allTriples d ∧
      (∀ v < d, triHasVert (triOf fc) v = true ↔ zOf v ∈ fc.val) ∧
      (∀ u v, u < d → v < d → ((triEdges (triOf fc)).contains (normPair u v) = true ↔ u ≠ v ∧ zOf u ∈ fc.val ∧ zOf v ∈ fc.val)) := by
    have hEx : ∃ a b c, fc.val = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c :=
      let ⟨a, b, c, hab, hac, hbc, hE⟩ := Finset.card_eq_three.mp fc.card; ⟨a, b, c, hE, hab, hac, hbc⟩
    dsimp only [triOf]; rw [dite_eq_left hEx]; obtain ⟨hEq, hab, hac, hbc⟩ := hEx.choose_spec.choose_spec.choose_spec
    have hSubD := (mem_dddFaces_iff D fc).mp hfc; rw [hEq] at hSubD
    have haD : hEx.choose ∈ DeepSites D := hSubD (Finset.mem_insert_self _ _)
    have hbD : hEx.choose_spec.choose ∈ DeepSites D := hSubD (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hcD : hEx.choose_spec.choose_spec.choose ∈ DeepSites D := hSubD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hvL (z) (hz : z ∈ DeepSites D) : vOf z < d := hLn ▸ List.idxOf_lt_length_of_mem (hMpS _ (ctx.idxLt hz))
    have hvZ (z) (hz : z ∈ DeepSites D) : zOf (vOf z) = z := by dsimp [zOf]; rw [getD0 (by rw [hLn]; exact hvL z hz), List.getElem_idxOf, ctx.idxGetD hz]
    have hvNe {x y} (hx : x ∈ DeepSites D) (hy : y ∈ DeepSites D) (hxy : x ≠ y) : vOf x ≠ vOf y := fun h => hxy (by rw [← hvZ x hx, ← hvZ y hy, h])
    have ⟨hIn, hVt, hEd⟩ := sortTriple_props (hvL _ haD) (hvL _ hbD) (hvL _ hcD) (hvNe haD hbD hab) (hvNe haD hcD hac) (hvNe hbD hcD hbc)
    have hMemV (x) (hx : x < d) : (x = vOf hEx.choose ∨ x = vOf hEx.choose_spec.choose ∨ x = vOf hEx.choose_spec.choose_spec.choose) ↔ zOf x ∈ fc.val := by
      have hM0 : zOf x ∈ fc.val ↔ zOf x = hEx.choose ∨ zOf x = hEx.choose_spec.choose ∨ zOf x = hEx.choose_spec.choose_spec.choose :=
        (Finset.ext_iff.mp hEq (zOf x)).trans (by simp only [mem_insert, Finset.mem_singleton])
      refine Iff.trans ?_ hM0.symm
      constructor
      · intro h; rcases h with h|h|h
        · exact Or.inl (by rw [h, hvZ _ haD])
        · exact Or.inr (Or.inl (by rw [h, hvZ _ hbD]))
        · exact Or.inr (Or.inr (by rw [h, hvZ _ hcD]))
      · intro h; rcases h with h|h|h
        · exact Or.inl (hZInj hx (hvL _ haD) (h.trans (hvZ _ haD).symm))
        · exact Or.inr (Or.inl (hZInj hx (hvL _ hbD) (h.trans (hvZ _ hbD).symm)))
        · exact Or.inr (Or.inr (hZInj hx (hvL _ hcD) (h.trans (hvZ _ hcD).symm)))
    exact ⟨hIn, fun v hv => (hVt v).trans (hMemV v hv), fun u v hu hv => (hEd u v).trans (and_congr_right fun _ => and_congr (hMemV u hu) (hMemV v hv))⟩
  let fcList := (dddFaces D).toList; let triList := fcList.map triOf
  have hTriNd : triList.Nodup := (List.nodup_map_iff_inj_on (nodup_toList _)).mpr fun f1 h1 f2 h2 hE => Subtype.ext (Finset.ext fun z => by
    have hf1 := mem_toList.mp h1; have hf2 := mem_toList.mp h2
    exact ⟨fun hz => by obtain ⟨v, hv, hZ⟩ := hZSurj ((mem_dddFaces_iff D f1).mp hf1 hz); have h := ((hTriProps f1 hf1).2.1 v hv).mpr (by rw [show zOf v = _ from hZ]; exact hz); rw [hE] at h; rw [← show zOf v = _ from hZ]; exact ((hTriProps f2 hf2).2.1 v hv).mp h,
           fun hz => by obtain ⟨v, hv, hZ⟩ := hZSurj ((mem_dddFaces_iff D f2).mp hf2 hz); have h := ((hTriProps f2 hf2).2.1 v hv).mpr (by rw [show zOf v = _ from hZ]; exact hz); rw [← hE] at h; rw [← show zOf v = _ from hZ]; exact ((hTriProps f1 hf1).2.1 v hv).mp h⟩)
  obtain ⟨ts, hTsMem, hTsPerm⟩ := perm_in_chooseK (allTriples d) triList hTriNd fun _ ht => let ⟨fc, hfc, hE⟩ := mem_map.mp ht; hE ▸ (hTriProps fc (mem_toList.mp hfc)).1
  rw [show triList.length = f by simp [triList, fcList, length_toList, hF]] at hTsMem
  have hCntP (P) : (ts.filter P).length = ((dddFaces D).filter fun fc => P (triOf fc) = true).card := by
    rw [(hTsPerm.filter P).length_eq, show triList.filter P = (fcList.filter fun fc => P (triOf fc)).map triOf from List.filter_map, length_map, ← toFinset_card_of_nodup ((nodup_toList _).filter _)]
    congr 1; ext fc; simp
  have hEdgeT (a b) (ha : a < d) (hb : b < d) : (a, b) ∈ walkDirEdges T ↔ ∃ k < s, (ctx.step (sh + k)).u = zOf a ∧ (ctx.step (sh + k)).v = zOf b :=
    ⟨fun h => by obtain ⟨k, hkR, hkE⟩ := mem_map.mp h; have hkL : k < s := hTL ▸ mem_range.mp hkR; rw [hTL, Prod.mk.injEq] at hkE
                 exact ⟨k, hkL, (hUAt k hkL).trans (congrArg zOf hkE.1), (hVAt k hkL).trans (congrArg zOf hkE.2)⟩,
     fun ⟨k, hkL, hU, hV⟩ => mem_map.mpr ⟨k, mem_range.mpr (hTL.symm ▸ hkL), by
       rw [hTL, Prod.mk.injEq]; exact ⟨hZInj (hTLt k hkL) ha (by exact (hUAt k hkL).symm.trans hU), hZInj (hTLt _ (mod_lt _ hsP)) hb (by exact (hVAt k hkL).symm.trans hV)⟩⟩⟩
  have hDirOw (a b) (ha : a < d) (hb : b < d) : (a, b) ∈ (walkDirEdges T).filter (fun p => !(walkDirEdges T).contains (p.2, p.1)) ↔
      a ≠ b ∧ ∃ fc ∈ ddsFaces D, ∃ fc2 ∈ dddFaces D, (zOf b, zOf a) ∈ directedEdges (positiveTriangle fc) ∧ zOf a ∈ fc2.val ∧ zOf b ∈ fc2.val := by
    constructor
    · intro hm; obtain ⟨hE, hNR⟩ := List.mem_filter.mp hm; obtain ⟨k, hkL, hU, hV⟩ := (hEdgeT a b ha hb).mp hE
      have hNW : (ctx.eD.idxOf (ctx.step (sh + k)).v, ctx.eD.idxOf (ctx.step (sh + k)).u) ∉ walkDirEdges ctx.W0 := fun hW => by
        obtain ⟨t2, ht2R, hEq2⟩ := mem_map.mp hW; have ht2L : t2 < s := by simpa [ctx.hW0Len] using mem_range.mp ht2R
        rw [ctx.hW0Len, ctx.hW0At t2 ht2L, ctx.hW0At ((t2 + 1) % s) (mod_lt _ hsP)] at hEq2
        have hN2 := ctx.hStepNext t2 (ht2L.trans_eq ctx.hStpLen.symm); simp only [ctx.hStpLen] at hN2
        have hIn := (hEdgeT b a hb ha).mpr ⟨(t2 + s - sh) % s, mod_lt _ hsP,
          by simpa [WalkCtx.step, cyc_shift hSh ht2L] using (hIdxInj (ctx.hU_mem _ _) (ctx.hV_mem _ _) (congrArg Prod.fst hEq2)).trans hV,
          by simpa [WalkCtx.step, cyc_shift hSh ht2L] using hN2.trans ((hIdxInj (ctx.hU_mem _ _) (ctx.hU_mem _ _) (congrArg Prod.snd hEq2)).trans hU)⟩
        rw [contains_iff_mem.mpr hIn] at hNR; cases hNR
      obtain ⟨fc2, hfc2, hu2, hv2⟩ := (dirRev_not_mem_iff ctx hIdxInj _ _).mp hNW
      have hU' : (ctx.step (sh + k)).u = zOf a := hU
      have hV' : (ctx.step (sh + k)).v = zOf b := hV
      exact ⟨fun h => ctx.hStepNe _ _ (hU'.trans ((congrArg zOf h).trans hV'.symm)), (ctx.step (sh + k)).face,
        (mem_inter.mp (((dr.st _).ddsF_iff _).mp (getElem_mem _))).2, fc2, hfc2, by rw [← hU', ← hV']; exact ctx.hStepDir _ _, hU' ▸ hu2, hV' ▸ hv2⟩
    · rintro ⟨hab, fc, hfc, fc2, hfc2, hDir, ha2, hb2⟩
      obtain ⟨_, _, ha1, hb1, _, _⟩ := directed_edge_owners D.normalizedCover _ hDir
      obtain ⟨t, ht, _, hUV⟩ := dds_step_of_face ctx hfc (hZMem a ha) (hZMem b hb) (fun h => hab (hZInj ha hb h)) hb1 ha1
      have ⟨hU, hV⟩ := hUV hDir; have hM : (sh + (t + s - sh) % s) % s = t := cyc_shift hSh (ht.trans_eq ctx.hStpLen)
      have hU' : (ctx.step (sh + (t + s - sh) % s)).u = zOf a := (congrArg CycleDDSStep.u (by dsimp [WalkCtx.step]; congr 1)).trans hU
      have hV' : (ctx.step (sh + (t + s - sh) % s)).v = zOf b := (congrArg CycleDDSStep.v (by dsimp [WalkCtx.step]; congr 1)).trans hV
      refine List.mem_filter.mpr ⟨(hEdgeT a b ha hb).mpr ⟨(t + s - sh) % s, mod_lt _ hsP, hU', hV'⟩, ?_⟩
      simp only [Bool.not_eq_true', Bool.eq_false_iff]; intro hBA
      obtain ⟨k2, _, hU2, hV2⟩ := (hEdgeT b a hb ha).mp (contains_iff_mem.mp hBA)
      exact (dirRev_not_mem_iff ctx hIdxInj t ht).mpr ⟨fc2, hfc2, hU ▸ ha2, hV ▸ hb2⟩ (mem_map.mpr
        ⟨(sh + k2) % s, mem_range.mpr (by rw [ctx.hW0Len]; exact mod_lt _ hsP), by
          rw [ctx.hW0Len, ctx.hW0At _ (mod_lt _ hsP), ctx.hW0At (((sh + k2) % s + 1) % s) (mod_lt _ hsP)]
          have hN2 := ctx.hStepNext ((sh + k2) % s) (by rw [ctx.hStpLen]; exact mod_lt _ hsP); simp only [ctx.hStpLen] at hN2
          exact Prod.ext (congrArg ctx.eD.idxOf (hU2.trans hV.symm)) (congrArg ctx.eD.idxOf (by simpa [WalkCtx.step, mod_add_mod, Nat.add_assoc] using hN2.symm.trans (hV2.trans hU.symm)))⟩)
  have hOwIff (u v) (hu : u < d) (hv : v < d) : normPair u v ∈ onewayUndir T ↔ u ≠ v ∧ ∃ fc ∈ ddsFaces D, ∃ fc2 ∈ dddFaces D, zOf u ∈ fc.val ∧ zOf v ∈ fc.val ∧ zOf u ∈ fc2.val ∧ zOf v ∈ fc2.val := by
    unfold onewayUndir; constructor
    · intro hM; obtain ⟨⟨a, b⟩, hab, hNorm⟩ := mem_map.mp hM; obtain ⟨k, hkR, hkE⟩ := mem_map.mp (List.mem_filter.mp hab).1
      have hkL : k < s := hTL ▸ mem_range.mp hkR; rw [hTL, Prod.mk.injEq] at hkE
      obtain ⟨hne, fc, hfc, fc2, hfc2, hDir, ha2, hb2⟩ := (hDirOw a b (hkE.1 ▸ hTLt k hkL) (hkE.2 ▸ hTLt _ (mod_lt _ hsP))).mp hab
      obtain ⟨_, _, ha1, hb1, _, _⟩ := directed_edge_owners D.normalizedCover _ hDir
      have hEqP : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
        dsimp only at hNorm; unfold normPair at hNorm
        by_cases h1 : a ≤ b <;> by_cases h2 : u ≤ v <;> simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at hNorm
        · exact Or.inl ⟨hNorm.1, hNorm.2⟩
        · exact Or.inr ⟨hNorm.1, hNorm.2⟩
        · exact Or.inr ⟨hNorm.2, hNorm.1⟩
        · exact Or.inl ⟨hNorm.2, hNorm.1⟩
      rcases hEqP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne, fc, hfc, fc2, hfc2, hb1, ha1, ha2, hb2⟩
      · exact ⟨hne.symm, fc, hfc, fc2, hfc2, ha1, hb1, hb2, ha2⟩
    · rintro ⟨huv, fc, hfc, fc2, hfc2, hu1, hv1, hu2, hv2⟩
      rcases (directed_or_swap_iff _ (positiveTriangle fc) (positiveTriangle_valid D.normalizedCover fc) (zOf v) (zOf u)).mpr
        ⟨fun h => huv (hZInj hu hv h.symm), (positiveTriangle_vertices fc) ▸ hv1, (positiveTriangle_vertices fc) ▸ hu1⟩ with h1 | h2
      · exact mem_map.mpr ⟨(u, v), (hDirOw u v hu hv).mpr ⟨huv, fc, hfc, fc2, hfc2, h1, hu2, hv2⟩, rfl⟩
      · exact mem_map.mpr ⟨(v, u), (hDirOw v u hv hu).mpr ⟨huv.symm, fc, hfc, fc2, hfc2, h2, hv2, hu2⟩, by unfold normPair; by_cases hle : v ≤ u <;> simp [hle] <;> omega⟩
  have hTriLt {e : Nat × Nat} {fc : D.Face} (hfc : fc ∈ dddFaces D) (hEt : e ∈ triEdges (triOf fc)) : e.1 < d ∧ e.2 < d ∧ e = normPair e.1 e.2 := by
    have hIn := (hTriProps fc hfc).1; unfold allTriples at hIn
    simp only [mem_flatMap, mem_range, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at hIn
    obtain ⟨x, hx, y, hy, z, hz, ⟨hxy, hyz⟩, hE⟩ := hIn; rw [← hE] at hEt
    simp only [triEdges, mem_cons, List.not_mem_nil, or_false] at hEt; rcases hEt with rfl|rfl|rfl <;> exact ⟨by omega, by omega, by simp [normPair]; omega⟩
  have hOk := all_eq_true.mp hChk ts hTsMem; dsimp only at hOk
  have hAllOk : ((onewayUndir T).all (fun e => (ts.filter fun t => (triEdges t).contains e).length == 1) &&
      ts.all (fun t => (triEdges t).any fun e => (onewayUndir T).contains e) &&
      ((ts.flatMap triEdges).eraseDups.all fun e => (onewayUndir T).contains e || (ts.filter fun t => (triEdges t).contains e).length == 2)) = true := by
    simp only [Bool.and_eq_true, all_eq_true, any_eq_true, Bool.or_eq_true, beq_iff_eq]
    refine ⟨⟨fun e he => ?_, fun t ht => ?_⟩, fun e he => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := mem_map.mp he; obtain ⟨k, hkR, hkE⟩ := mem_map.mp (List.mem_filter.mp hp).1
      have hkL : k < s := hTL ▸ mem_range.mp hkR; rw [hTL, Prod.mk.injEq] at hkE
      have hp1 : p.1 < d := hkE.1 ▸ hTLt k hkL; have hp2 : p.2 < d := hkE.2 ▸ hTLt _ (mod_lt _ hsP)
      obtain ⟨hne, fc, hfc, fc2, hfc2, h1, h2, h1', h2'⟩ := (hOwIff p.1 p.2 hp1 hp2).mp (mem_map.mpr ⟨p, hp, rfl⟩)
      rw [hCntP, show ((dddFaces D).filter fun g => (triEdges (triOf g)).contains (normPair p.1 p.2) = true) = {fc2} by
        ext g; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun ⟨hg, hEd⟩ => by
          obtain ⟨_, hgu, hgv⟩ := ((hTriProps g hg).2.2 p.1 p.2 hp1 hp2).mp hEd
          obtain ⟨fc2', _, _, _, _, hU⟩ := second_face_deep fc (hZMem p.1 hp1) (hZMem p.2 hp2) (fun h => hne (hZInj hp1 hp2 h)) h1 h2
          have hNo (w) (hw : w ∈ dddFaces D) (he : w = fc) : False := by have c1 := (Finset.mem_filter.mp hw).2; have c2 := (Finset.mem_filter.mp hfc).2; rw [he] at c1; omega
          exact ((hU g hgu hgv).resolve_left (hNo g hg)).trans ((hU fc2 h1' h2').resolve_left (hNo fc2 hfc2)).symm,
          fun h => h ▸ ⟨hfc2, ((hTriProps fc2 hfc2).2.2 p.1 p.2 hp1 hp2).mpr ⟨hne, h1', h2'⟩⟩⟩, card_singleton]
    · obtain ⟨fc, hfc, rfl⟩ := mem_map.mp (hTsPerm.subset ht); have hfc' := mem_toList.mp hfc
      obtain ⟨a, b, c, hab, hac, hbc, hEq⟩ := Finset.card_eq_three.mp fc.card
      have haD := (mem_dddFaces_iff D fc).mp hfc' (x := a) (by rw [hEq]; simp)
      have hbD := (mem_dddFaces_iff D fc).mp hfc' (x := b) (by rw [hEq]; simp)
      have hcD := (mem_dddFaces_iff D fc).mp hfc' (x := c) (by rw [hEq]; simp)
      obtain ⟨f1, hn1, ha1, hb1, hC1, _⟩ := second_face_deep fc haD hbD hab (by rw [hEq]; simp) (by rw [hEq]; simp)
      obtain ⟨f2, hn2, ha2, hc2, hC2, _⟩ := second_face_deep fc haD hcD hac (by rw [hEq]; simp) (by rw [hEq]; simp)
      obtain ⟨f3, hn3, hb3, hc3, hC3, _⟩ := second_face_deep fc hbD hcD hbc (by rw [hEq]; simp) (by rw [hEq]; simp)
      have hPick {x y : Fin D.m} {g : D.Face} (hxD : x ∈ DeepSites D) (hyD : y ∈ DeepSites D) (hxy : x ≠ y)
          (hxf : x ∈ fc.val) (hyf : y ∈ fc.val) (hg : g ∈ ddsFaces D) (hxg : x ∈ g.val) (hyg : y ∈ g.val) :
          ∃ e ∈ triEdges (triOf fc), (onewayUndir T).contains e = true :=
        let ⟨u, hu, hZu⟩ := hZSurj hxD; let ⟨v, hv, hZv⟩ := hZSurj hyD
        have hNeUV : u ≠ v := fun h => hxy (hZu.symm.trans ((congrArg zOf h).trans hZv))
        have hUx : zOf u ∈ fc.val := by rw [show zOf u = x from hZu]; exact hxf
        have hVy : zOf v ∈ fc.val := by rw [show zOf v = y from hZv]; exact hyf
        have hUg : zOf u ∈ g.val := by rw [show zOf u = x from hZu]; exact hxg
        have hVg : zOf v ∈ g.val := by rw [show zOf v = y from hZv]; exact hyg
        ⟨normPair u v, contains_iff_mem.mp (((hTriProps fc hfc').2.2 u v hu hv).mpr ⟨hNeUV, hUx, hVy⟩),
          contains_iff_mem.mpr ((hOwIff u v hu hv).mpr ⟨hNeUV, g, hg, fc, hfc', hUg, hVg, hUx, hVy⟩)⟩
      by_cases d1 : f1 ∈ ddsFaces D; · exact hPick haD hbD hab (by rw [hEq]; simp) (by rw [hEq]; simp) d1 ha1 hb1
      by_cases d2 : f2 ∈ ddsFaces D; · exact hPick haD hcD hac (by rw [hEq]; simp) (by rw [hEq]; simp) d2 ha2 hc2
      by_cases d3 : f3 ∈ ddsFaces D; · exact hPick hbD hcD hbc (by rw [hEq]; simp) (by rw [hEq]; simp) d3 hb3 hc3
      exfalso; have d1' := hC1.resolve_left d1; have d2' := hC2.resolve_left d2; have d3' := hC3.resolve_left d3
      have hNeF (g1 g2 : D.Face) (h1 : g1 ≠ fc) (ha' : a ∈ g1.val ∨ a ∈ g2.val) (hb' : b ∈ g1.val ∨ b ∈ g2.val) (hc' : c ∈ g1.val ∨ c ∈ g2.val) (he : g1 = g2) : False :=
        h1 (Subtype.ext (eq_of_subset_of_card_le (by rw [hEq]; intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> [exact ha'.elim id (he ▸ ·); exact hb'.elim id (he ▸ ·); exact hc'.elim id (he ▸ ·)]) (by rw [fc.card, g1.card])).symm)
      have h12 := hNeF f1 f2 hn1 (Or.inl ha1) (Or.inl hb1) (Or.inr hc2); have h13 := hNeF f1 f3 hn1 (Or.inl ha1) (Or.inl hb1) (Or.inr hc3); have h23 := hNeF f2 f3 hn2 (Or.inl ha2) (Or.inr hb3) (Or.inl hc2)
      have hC := card_le_card (show ({fc, f1, f2, f3} : Finset D.Face) ⊆ dddFaces D from fun g hg => by simp at hg; rcases hg with rfl|rfl|rfl|rfl <;> assumption)
      rw [card_insert_of_notMem (by simp only [mem_insert, Finset.mem_singleton, not_or]; exact ⟨hn1.symm, hn2.symm, hn3.symm⟩),
          card_insert_of_notMem (by simp only [mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩),
          card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h23), card_singleton] at hC; omega
    · rw [mem_eraseDups, mem_flatMap] at he; obtain ⟨t, ht, hEt⟩ := he
      obtain ⟨fc, hfc, rfl⟩ := mem_map.mp (hTsPerm.subset ht); have hfc' := mem_toList.mp hfc
      obtain ⟨h1L, h2L, hNP⟩ := hTriLt hfc' hEt; rw [hNP] at hEt ⊢
      obtain ⟨hne, h1, h2⟩ := ((hTriProps fc hfc').2.2 e.1 e.2 h1L h2L).mp (contains_iff_mem.mpr hEt)
      obtain ⟨fc2, hne2, h1', h2', hCls, hUniq⟩ := second_face_deep fc ((mem_dddFaces_iff D fc).mp hfc' h1) ((mem_dddFaces_iff D fc).mp hfc' h2) (fun h => hne (hZInj h1L h2L h)) h1 h2
      rcases hCls with hDds | hDdd
      · exact Or.inl (contains_iff_mem.mpr ((hOwIff e.1 e.2 h1L h2L).mpr ⟨hne, fc2, hDds, fc, hfc', h1', h2', h1, h2⟩))
      · right; rw [hCntP, show ((dddFaces D).filter fun g => (triEdges (triOf g)).contains (normPair e.1 e.2) = true) = {fc, fc2} by
          ext g; simp only [Finset.mem_filter, mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hg, hEd⟩ => let ⟨_, hgu, hgv⟩ := ((hTriProps g hg).2.2 e.1 e.2 h1L h2L).mp hEd; hUniq g hgu hgv,
            fun h => by rcases h with rfl|rfl <;> exact ⟨‹_›, ((hTriProps _ ‹_›).2.2 e.1 e.2 h1L h2L).mpr ⟨hne, ‹_›, ‹_›⟩⟩⟩, card_pair hne2.symm]
  rw [hAllOk] at hOk; simp only [↓reduceIte, any_eq_true, Bool.and_eq_true, beq_iff_eq, all_eq_true] at hOk
  obtain ⟨⟨ed, ec⟩, hMemP, ⟨hDegE, _⟩, hC2⟩ := hOk; refine ⟨(ed, ec), hMemP, fun v hv => ?_, fun e he => ?_⟩
  · dsimp only; have hGE := congrArg (fun xs => xs.getD v 0) hDegE
    rw [show ed.getD v 0 = (ts.filter fun t => triHasVert t v).length by rw [← hGE, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]; rfl, hCntP]
    unfold deepDddCount incidentFaces; congr 1; ext fc; simp only [Finset.mem_filter, mem_inter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, ((hTriProps fc h2).2.1 v hv).mpr h1.2⟩, fun ⟨h1, h2⟩ => ⟨⟨Finset.mem_univ fc, ((hTriProps fc h1).2.1 v hv).mp h2⟩, h1⟩⟩
  · obtain ⟨hInAll, _⟩ := List.mem_filter.mp (contains_iff_mem.mp (hC2 e he))
    rw [mem_eraseDups, mem_flatMap] at hInAll; obtain ⟨t, ht, hEt⟩ := hInAll
    obtain ⟨fc, hfc, rfl⟩ := mem_map.mp (hTsPerm.subset ht); have hfc' := mem_toList.mp hfc
    obtain ⟨h1L, h2L, hNP⟩ := hTriLt hfc' hEt; rw [hNP] at hEt
    obtain ⟨hne, h1, h2⟩ := ((hTriProps fc hfc').2.2 e.1 e.2 h1L h2L).mp (contains_iff_mem.mpr hEt)
    exact ⟨h1L, h2L, adjacent_of_face D fc (fun h => hne (hZInj h1L h2L h)) h1 h2⟩

private theorem d45_clean_profile (D : RVC) (hT : ResidualTarget D) (hm30 : D.m = 30) (dr : RingData D)
    (hOther : ∀ i : Fin dr.C.length, ∃ f2 : D.Face, f2 ≠ (dr.st i).fOut ∧ dr.C.vertex i ∈ f2.val ∧
      dr.C.vertex (finRotate dr.C.length i) ∈ f2.val ∧ ∃ o ∈ BoundarySites D, o ∈ f2.val)
    {d K' dMin dMax : Nat} (hd : d = 4 ∨ d = 5) (hD : deepCount D = d) (hCLen : dr.C.length = K')
    (hFLe : (dddFaces D).card ≤ if d = 4 then 2 else 3)
    (hDeg : ∀ z ∈ DeepSites D, dMin ≤ siteDegree D z ∧ siteDegree D z ≤ dMax) (noAdj44 : Bool)
    (hNoAdj : noAdj44 = true → ∀ d1 ∈ DeepSites D, ∀ d2 ∈ DeepSites D, VoronoiAdjacent D.center d1 d2 → siteDegree D d1 = 4 → siteDegree D d2 = 4 → False)
    (hD5 : d = 5 → (dddFaces D).card = 1 → K' = 9 ∧ dMin = 4 ∧ dMax = 9 ∧ noAdj44 = true)
    {target : List (List Nat)}
    (hTargetSub : ∀ L ∈ (if d = 4 then enumD4ByF (dddFaces D).card K' dMin dMax noAdj44 false
      else if (dddFaces D).card = 1 ∧ d = 5 ∧ K' = 9 ∧ dMin = 4 ∧ dMax = 9 ∧ noAdj44 = true then
        enumD5ByF 1 9 4 9 true ++ d5F1CFixedHShells
      else enumD5ByF (dddFaces D).card K' dMin dMax noAdj44), L ∈ target) :
    ∃ (p0 : Nat) (L : List Nat), L.length = K' ∧ (∀ t < K', 3 + (dr.stAt (p0 + t)).ddsF.length = L.getD t 0) ∧ canonHShell L.toArray ∈ target := by
  classical
  set f := (dddFaces D).card; set s := (ddsFaces D).card
  have hsEq : s = 2 * d - 2 - f := by have := dr.hEulerD; rw [hD] at this; omega
  have hsGeD : d ≤ s := by rcases hd with rfl|rfl <;> simp_all <;> omega
  have hsP : 0 < s := by omega
  have hCP := dr.C.length_pos; have hdP : 0 < d := by omega
  have hFLe3 : f ≤ 3 := by rcases hd with rfl|rfl; exact hFLe.trans (by decide); exact by simpa using hFLe
  let stp : List (CycleDDSStep D dr.C dr.st 0) := flattenCycleSteps D dr.C dr.st 0
  have hStpLen : stp.length = s := by
    rw [show stp = (List.finRange dr.C.length).flatMap fun off => (List.finRange (dr.stAt off.val).ddsF.length).map fun r => (⟨off.val, off.isLt, r.val, r.isLt⟩ : CycleDDSStep D dr.C dr.st 0) from rfl, List.length_flatMap]
    simp only [length_map, List.length_finRange]; rw [← Fin.sum_univ_def]
    exact (Finset.sum_congr rfl fun i _ => st_val dr (dr.fin_lt i.isLt) (fun _ x => x.ddsF.length)).trans dr.hSumDds
  have ⟨hMono0, hCov0⟩ := flatMap_finRange_lex (fun off : Fin dr.C.length => (dr.stAt off.val).ddsF.length)
    (fun off r => (⟨off.val, off.isLt, r.val, r.isLt⟩ : CycleDDSStep D dr.C dr.st 0)) (fun p => (p.off, p.r)) (fun _ _ => rfl)
  have hMono : ∀ t1 t2 (h1 : t1 < stp.length) (h2 : t2 < stp.length), t1 < t2 →
      (stp[t1]'h1).off < (stp[t2]'h2).off ∨ ((stp[t1]'h1).off = (stp[t2]'h2).off ∧ (stp[t1]'h1).r < (stp[t2]'h2).r) := hMono0
  have hCov (o) (ho : o < dr.C.length) (r) (hr : r < (dr.stAt o).ddsF.length) : ∃ t, ∃ (ht : t < stp.length), (stp[t]'ht).off = o ∧ (stp[t]'ht).r = r :=
    let ⟨t, ht, hE⟩ := hCov0 ⟨o, ho⟩ ⟨r, hr⟩; ⟨t, ht, congrArg CycleDDSStep.off hE, congrArg CycleDDSStep.r hE⟩
  have hStepDir (t) (ht : t < stp.length) : ((stp[t]'ht).v, (stp[t]'ht).u) ∈ directedEdges (positiveTriangle (stp[t]'ht).face) := by
    let p := stp[t]'ht; let idx := dr.fin p.off
    have hPrevS : (dr.st idx).sPrev ∈ ShellSites D := (dr.hPrev idx) ▸ dr.hS (finRotate dr.C.length |>.symm idx)
    exact (ddsF_dir_eq (dr.hS idx) (dr.st idx) hPrevS p.r p.hrLt).2.2
  have hStepNe (t) (ht : t < stp.length) : (stp[t]'ht).u ≠ (stp[t]'ht).v := fun he => by
    obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners D.normalizedCover _ (hStepDir t ht); exact hne he.symm
  have hU_mem (t) (ht : t < stp.length) : (stp[t]'ht).u ∈ DeepSites D :=
    (dr.st (dr.fin (stp[t]'ht).off)).ddsV_mem _ (getElem_mem (cycleDDSStep_idx_lt (stp[t]'ht)).1)
  have hV_mem (t) (ht : t < stp.length) : (stp[t]'ht).v ∈ DeepSites D :=
    (dr.st (dr.fin (stp[t]'ht).off)).ddsV_mem _ (getElem_mem (cycleDDSStep_idx_lt (stp[t]'ht)).2)
  have hStepFH (t) (ht : t < stp.length) : (stp[t]'ht).u ∈ (stp[t]'ht).face.val ∧ (stp[t]'ht).v ∈ (stp[t]'ht).face.val := by
    let p := stp[t]'ht; let idx := dr.fin p.off
    have hv := (dr.st idx).ddsF_verts p.r p.hrLt
    dsimp only [CycleDDSStep.face, CycleDDSStep.u, CycleDDSStep.v]
    rw [hv]; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hFaceInj (t1 t2) (h1 : t1 < stp.length) (h2 : t2 < stp.length) (hF : (stp[t1]'h1).face = (stp[t2]'h2).face) : t1 = t2 := by
    obtain ⟨_, _, hU⟩ := dr.hDdsUniq _ (mem_inter.mp (((dr.st _).ddsF_iff _).mp (getElem_mem (stp[t1]'h1).hrLt))).2
    have hO : (stp[t1]'h1).off = (stp[t2]'h2).off := by
      have hM2 : (stp[t2]'h2).face ∈ (dr.st (dr.fin (stp[t2]'h2).off)).ddsF := getElem_mem (stp[t2]'h2).hrLt
      rw [← hF] at hM2; have hv := congrArg Fin.val ((hU _ (getElem_mem (stp[t1]'h1).hrLt)).trans (hU _ hM2).symm)
      simpa [RingData.fin, mod_eq_of_lt (stp[t1]'h1).hoffLt, mod_eq_of_lt (stp[t2]'h2).hoffLt] using hv
    have hR := (List.Nodup.getElem_inj_iff (dr.stAt (stp[t1]'h1).off).ddsF_nodup).mp
      ((step_face_eq (stp[t1]'h1) rfl rfl (stp[t1]'h1).hrLt).symm.trans (hF.trans (step_face_eq (stp[t2]'h2) hO.symm rfl (Nat.lt_of_lt_of_eq (stp[t2]'h2).hrLt (st_val dr (congrArg dr.fin hO.symm) (fun _ x => x.ddsF.length))))))
    by_contra hne; rcases lt_or_gt_of_ne hne with h|h <;> rcases hMono _ _ _ _ h with hl | ⟨_, hr⟩ <;> omega
  have hFaceSurj (fc : D.Face) (hfc : fc ∈ ddsFaces D) : ∃ t, ∃ (ht : t < stp.length), (stp[t]'ht).face = fc := by
    obtain ⟨i, hi, _⟩ := dr.hDdsUniq fc hfc; obtain ⟨r, hr, hrE⟩ := List.getElem_of_mem hi
    have hI := dr.fin_lt i.isLt; have hFL := st_val dr hI (fun _ x => x.ddsF.length)
    obtain ⟨t, ht, hO, hR⟩ := hCov i.val i.isLt r (hFL.symm ▸ hr)
    have hG : (dr.stAt i.val).ddsF[r]'(hFL.symm ▸ hr) = (dr.st i).ddsF[r]'hr := by
      have : ∀ (j : Fin dr.C.length) (hj : j = i) (hr' : r < (dr.st j).ddsF.length), (dr.st j).ddsF[r]'hr' = (dr.st i).ddsF[r]'hr := by rintro _ rfl _; rfl
      exact this _ hI _
    exact ⟨t, ht, (step_face_eq (stp[t]'ht) hO hR (hFL.symm ▸ hr)).trans (hG.trans hrE)⟩
  have hLexLt {t1 t2} (h1 : t1 < stp.length) (h2 : t2 < stp.length)
      (hL : (stp[t1]'h1).off < (stp[t2]'h2).off ∨ ((stp[t1]'h1).off = (stp[t2]'h2).off ∧ (stp[t1]'h1).r < (stp[t2]'h2).r)) : t1 < t2 := by
    by_contra hGe; rcases eq_or_lt_of_le (Nat.le_of_not_lt hGe) with rfl | hGt; · rcases hL with h | ⟨_, h⟩ <;> omega
    rcases hMono t2 t1 h2 h1 hGt with h | ⟨hE, h⟩ <;> rcases hL with h' | ⟨hE', h'⟩ <;> omega
  have hStepNext (t) (ht : t < stp.length) : (stp[t]'ht).v = (stp[(t + 1) % stp.length]'(mod_lt _ (by omega))).u := by
    have hStepEq (t) (ht : t < stp.length) : (stp[t]'ht).v = (stp[(t + 1) % stp.length]'(mod_lt _ (by omega))).u := by
      have htN := mod_lt (t + 1) (by omega : 0 < stp.length)
      have hpL := (stp[t]'ht).hoffLt; have hqL := (stp[(t + 1) % stp.length]'htN).hoffLt
      have hrP := (stp[t]'ht).hrLt; have hrQ := (stp[(t + 1) % stp.length]'htN).hrLt
      by_cases hSame : (stp[t]'ht).r + 1 < (dr.stAt (stp[t]'ht).off).ddsF.length
      · obtain ⟨t', ht', hO', hR'⟩ := hCov (stp[t]'ht).off hpL ((stp[t]'ht).r + 1) hSame
        have htt' := hLexLt ht ht' (Or.inr ⟨hO'.symm, by rw [hR']; exact Nat.lt_succ_self _⟩)
        have hEqT : (t + 1) % stp.length = t' := by
          rw [mod_eq_of_lt (by omega)]; by_contra hne; have hS1 : t + 1 < stp.length := by omega
          rcases hMono (t + 1) t' hS1 ht' (by omega) with h1 | ⟨h1, h2⟩ <;> rcases hMono t (t + 1) ht hS1 (by omega) with h3 | ⟨h3, h4⟩ <;> omega
        exact (step_v_eq (stp[t]'ht) rfl rfl hrP).trans (step_u_eq (stp[(t + 1) % stp.length]'htN) (by simpa [hEqT] using hO') (by simpa [hEqT] using hR') hSame).symm
      · have hpEnd : (stp[t]'ht).r + 1 = (dr.stAt (stp[t]'ht).off).ddsF.length := by change (stp[t]'ht).r < (dr.stAt (stp[t]'ht).off).ddsF.length at hrP; omega
        have hqR0 : (stp[(t + 1) % stp.length]'htN).r = 0 := by
          by_contra hNe0; obtain ⟨t', ht', hO', hR'⟩ := hCov (stp[(t + 1) % stp.length]'htN).off hqL ((stp[(t + 1) % stp.length]'htN).r - 1) (by change (stp[(t + 1) % stp.length]'htN).r < (dr.stAt _).ddsF.length at hrQ; omega)
          have ht'q := hLexLt ht' htN (Or.inr ⟨hO', by omega⟩)
          by_cases hWrap : t + 1 < stp.length
          · have hN_eq : (t + 1) % stp.length = t + 1 := mod_eq_of_lt hWrap
            rcases eq_or_lt_of_le (show t' ≤ t by omega) with hEq' | hLt
            · have hStEq : stp[t]'ht = stp[t']'ht' := by congr 1; exact hEq'.symm
              have hO'' : (stp[t]'ht).off = (stp[(t + 1) % stp.length]'htN).off := (congrArg CycleDDSStep.off hStEq).trans hO'
              have hL : (dr.stAt (stp[t]'ht).off).ddsF.length = (dr.stAt (stp[(t + 1) % stp.length]'htN).off).ddsF.length :=
                st_val dr (congrArg dr.fin hO'') (fun _ x => x.ddsF.length)
              have hR'' : (stp[t]'ht).r = (stp[(t + 1) % stp.length]'htN).r - 1 := (congrArg CycleDDSStep.r hStEq).trans hR'
              have hQ : (stp[(t + 1) % stp.length]'htN).r < (dr.stAt (stp[(t + 1) % stp.length]'htN).off).ddsF.length := hrQ
              omega
            · rcases hMono t' t ht' ht hLt with h1 | ⟨h1, _⟩ <;> rcases hMono t ((t + 1) % stp.length) ht htN (by omega) with h2 | ⟨h2, _⟩ <;> omega
          · rw [show (t + 1) % stp.length = 0 by rw [show t + 1 = stp.length by omega, Nat.mod_self]] at ht'q; omega
        let pO := (stp[t]'ht).off; let qO := (stp[(t + 1) % stp.length]'htN).off
        let k := if pO < qO then qO - pO else qO + dr.C.length - pO
        have hEnd : (pO + k) % dr.C.length = qO % dr.C.length := by
          dsimp [k]; split_ifs; · rw [show pO + (qO - pO) = qO by omega]
          rw [show pO + (qO + dr.C.length - pO) = qO + dr.C.length by omega, add_mod_right]
        have hCh := zero_chain_vRL dr pO k (fun j h1 h2 => by
          by_contra hNZ; let o := (pO + j) % dr.C.length
          obtain ⟨t', ht', hO', _⟩ := hCov o (mod_lt _ hCP) 0 (by rw [st_val dr (dr.fin_eq (Nat.mod_mod _ _)) (fun _ x => x.ddsF.length)]; exact Nat.pos_of_ne_zero hNZ)
          have hOM : o = if pO + j < dr.C.length then pO + j else pO + j - dr.C.length := by
            dsimp [o]; split_ifs with c; exact mod_eq_of_lt c
            exact (Nat.mod_eq_sub_mod (by omega)).trans (mod_eq_of_lt (by dsimp [k] at h2; split_ifs at h2 <;> omega))
          by_cases hWrap : t + 1 < stp.length
          · have hN_eq : (t + 1) % stp.length = t + 1 := mod_eq_of_lt hWrap
            have hpq : pO < qO := (hMono t ((t + 1) % stp.length) ht htN (by omega)).elim id fun ⟨hEqO, _⟩ => by
              exfalso; have := st_val dr (congrArg dr.fin hEqO) (fun _ x => x.ddsF.length); omega
            have hSumL : pO + j < dr.C.length := by dsimp [k] at h2; rw [ite_eq_left hpq] at h2; omega
            have := hLexLt ht ht' (Or.inl (by change pO < (stp[t']'ht').off; rw [hO', hOM, ite_eq_left hSumL]; omega))
            have := hLexLt ht' htN (Or.inl (by change (stp[t']'ht').off < qO; rw [hO', hOM, ite_eq_left hSumL]; dsimp [k] at h2; rw [ite_eq_left hpq] at h2; omega)); omega
          · have hN0 : (t + 1) % stp.length = 0 := by rw [show t + 1 = stp.length by omega, Nat.mod_self]
            have hqp : qO ≤ pO := by
              by_cases h0t : 0 = t
              · exact le_of_eq (by dsimp [qO, pO]; simp [hN0, h0t])
              · have hQ0 : (stp[0]'(by omega)).off = qO := by dsimp [qO]; simp [hN0]
                rcases hMono 0 t (by omega) ht (by omega) with h | ⟨h, _⟩ <;> omega
            by_cases c : pO + j < dr.C.length
            · have := hLexLt ht ht' (Or.inl (by change pO < (stp[t']'ht').off; rw [hOM, ite_eq_left c] at hO'; omega)); omega
            · have hKj : j < qO + dr.C.length - pO := by dsimp [k] at h2; rw [ite_eq_right (by omega)] at h2; exact h2
              have := hLexLt ht' (by omega : 0 < stp.length) (Or.inl (by change (stp[t']'ht').off < (stp[0]'(by omega)).off; rw [hO', hOM, ite_eq_right c, show (stp[0]'(by omega)).off = qO by dsimp [qO]; simp [hN0]]; omega)); omega)
          (by dsimp [k]; split_ifs <;> omega)
        exact (step_v_vR (stp[t]'ht) rfl hpEnd).trans (hCh.trans ((st_val dr (dr.fin_eq hEnd) (fun _ x => x.vL)).trans (step_u_vL (stp[(t + 1) % stp.length]'htN) rfl hqR0).symm))
    exact hStepEq t ht
  let eD := (DeepSites D).toList; have heD_nd : eD.Nodup := nodup_toList _
  have heD_len : eD.length = d := by rw [length_toList, DeepSites_card, hD]
  have heD_mem (z) : z ∈ eD ↔ z ∈ DeepSites D := mem_toList
  let W0 := (List.range s).map fun t => eD.idxOf (stp[t % stp.length]'(mod_lt _ (by omega))).u
  have hW0Len : W0.length = s := by simp [W0]
  have hW0At (t) (ht : t < s) : W0.getD t 0 = eD.idxOf (stp[t]'(by omega)).u := by simp [W0, List.getD, ht, mod_eq_of_lt (by omega : t < stp.length)]
  have hIdxLt (z) (hz : z ∈ DeepSites D) : eD.idxOf z < d := heD_len ▸ List.idxOf_lt_length_of_mem ((heD_mem z).mpr hz)
  have hIdxInj {a b} (ha : a ∈ DeepSites D) (hb : b ∈ DeepSites D) (he : eD.idxOf a = eD.idxOf b) : a = b :=
    (List.getElem_idxOf (List.idxOf_lt_length_of_mem ((heD_mem a).mpr ha))).symm.trans ((by congr 1 : eD[eD.idxOf a]'_ = eD[eD.idxOf b]'_).trans (List.getElem_idxOf (List.idxOf_lt_length_of_mem ((heD_mem b).mpr hb))))
  let dflt : Fin D.m := Classical.choice (let ⟨z, _⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by rw [DeepSites_card, hD]; omega); ⟨z⟩)
  let ctx : WalkCtx D dr d s := ⟨hsP, stp, hStpLen, hMono, hCov, hStepDir, hStepNe, hU_mem, hV_mem, hStepFH, hFaceInj, hFaceSurj, hStepNext, eD, heD_nd, heD_len, heD_mem, W0, hW0Len, hW0At, fun _ hx => let ⟨_, _, h⟩ := mem_map.mp hx; h ▸ hIdxLt _ (hU_mem _ _), dflt⟩
  have hW0Surj (v) (hv : v < d) : v ∈ W0 := by
    have hvL : v < eD.length := by rw [heD_len]; exact hv
    let z := eD[v]'hvL; have hzD := (heD_mem z).mp (getElem_mem hvL)
    have hImg := deep_shell_neighbors_eq_ddsV_image D hT hm30 dr.C dr.hImgDS dr.st dr.hNext dr.hPrev hzD
    have hShPos : 0 < shellNeighborDegree D z := by
      by_contra h0; have hDss0 : deepDdsCount D z = 0 := by
        by_contra hne; obtain ⟨fc, hfc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        obtain ⟨t, ht, hE⟩ := hFaceSurj fc (mem_inter.mp hfc).2
        have hzf : z ∈ ((dr.st (dr.fin (stp[t]'ht).off)).ddsF[(stp[t]'ht).r]'(stp[t]'ht).hrLt).val := by
          have hz0 := (Finset.mem_filter.mp (mem_inter.mp hfc).1).2; rw [← hE] at hz0; exact hz0
        rw [(dr.st (dr.fin (stp[t]'ht).off)).ddsF_verts (stp[t]'ht).r (stp[t]'ht).hrLt] at hzf; simp only [mem_insert, Finset.mem_singleton] at hzf
        have hzIn : z ∈ (dr.st (dr.fin (stp[t]'ht).off)).ddsV := by
          rcases hzf.resolve_left (fun h => disjoint_left.mp (disjoint_shell_deep D) (show z ∈ ShellSites D by rw [h]; exact dr.hS _) hzD) with h1|h2
          · rw [h1]; exact getElem_mem (cycleDDSStep_idx_lt (stp[t]'ht)).1
          · rw [h2]; exact getElem_mem (cycleDDSStep_idx_lt (stp[t]'ht)).2
        exact Nat.ne_of_gt (show 0 < (neighbors D.center z ∩ ShellSites D).card by rw [hImg]; exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem_univ _, hzIn⟩)⟩) (by change shellNeighborDegree D z = 0; omega)
      have hS := deep_dss_run_n2_n3_on_cover D hzD; have hGe4 : 4 ≤ siteDegree D z := interior_degree_ge_four D (DeepSites_subset_interior D hzD)
      have h0b : deepDdsCount D z = 2 * deepBranchCount D z := hS.1
      have h1 : deepDegree D z = deepDddCount D z + deepBranchCount D z := hS.2.1
      have : deepDddCount D z ≤ f := by unfold deepDddCount; exact card_le_card inter_subset_right
      have hSp := (deep_site_degree_split D hzD).2
      change siteDegree D z = deepDegree D z + shellNeighborDegree D z at hSp; omega
    obtain ⟨_, hw⟩ := Finset.card_pos.mp hShPos; obtain ⟨i, hiF, _⟩ := mem_image.mp (hImg ▸ hw); have hzV := (Finset.mem_filter.mp hiF).2
    have hExU : ∃ t, ∃ (ht : t < stp.length), (stp[t]'ht).u = z := by
      by_cases h0 : (dr.st i).ddsF.length = 0
      · obtain ⟨fc, hfc⟩ := Finset.card_pos.mp (show 0 < (ddsFaces D).card by omega)
        obtain ⟨a0, ha0, _⟩ := dr.hDdsUniq fc hfc; obtain ⟨kM, _, _, hkNZ, _, _, hVL⟩ := prev_pos_ddsF dr h0 (List.length_pos_of_mem ha0)
        have hzL : z = (dr.st i).vL := by
          obtain ⟨r, hr, hRE⟩ := List.getElem_of_mem hzV
          have hr0 : r = 0 := by have hL := (dr.st i).hLen; rw [h0] at hL; omega
          have hr' : 0 < (dr.st i).ddsV.length := hr0 ▸ hr
          have hh := (dr.st i).ddsV_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hr'] at hh
          exact hRE.symm.trans ((by congr 1 : (dr.st i).ddsV[r]'hr = (dr.st i).ddsV[0]'hr').trans (Option.some.inj hh))
        let a := (i.val + dr.C.length - kM) % dr.C.length
        obtain ⟨t, ht, hO, hR⟩ := hCov a (mod_lt _ hCP) ((dr.stAt a).ddsF.length - 1) (by change 0 < (dr.stAt a).ddsF.length at hkNZ; omega)
        exact ⟨(t + 1) % stp.length, mod_lt _ (by omega), (hStepNext t ht).symm.trans ((step_v_vR (stp[t]'ht) hO (by change 0 < (dr.stAt a).ddsF.length at hkNZ; omega)).trans (hVL.trans hzL.symm))⟩
      · obtain ⟨r, hr, hrE⟩ := List.getElem_of_mem hzV; have hI := dr.fin_lt i.isLt
        have hFL := st_val dr hI (fun _ x => x.ddsF.length)
        have hG {rr : Nat} (h1 : rr < (dr.stAt i.val).ddsV.length) (h2 : rr < (dr.st i).ddsV.length) : (dr.stAt i.val).ddsV[rr]'h1 = (dr.st i).ddsV[rr]'h2 := by
          have : ∀ (j : Fin dr.C.length) (hj : j = i) (ha : rr < (dr.st j).ddsV.length), (dr.st j).ddsV[rr]'ha = (dr.st i).ddsV[rr]'h2 := by rintro _ rfl _; rfl
          exact this _ hI _
        by_cases hlt : r < (dr.st i).ddsF.length
        · obtain ⟨t, ht, hO, hR⟩ := hCov i.val i.isLt r (hFL.symm ▸ hlt)
          exact ⟨t, ht, (step_u_eq (stp[t]'ht) hO hR (hFL.symm ▸ hlt)).trans ((hG _ hr).trans hrE)⟩
        · have hPosI : 0 < (dr.st i).ddsF.length := Nat.pos_of_ne_zero h0
          have hrM : r - 1 < (dr.st i).ddsF.length := by have := (dr.st i).hLen; omega
          obtain ⟨t, ht, hO, hR⟩ := hCov i.val i.isLt (r - 1) (hFL.symm ▸ hrM)
          have hAdd : r - 1 + 1 = r := by omega
          have hG2 : (dr.stAt i.val).ddsV[r - 1 + 1]'(by rw [hAdd]; rw [st_val dr hI (fun _ x => x.ddsV.length)]; exact hr) = (dr.stAt i.val).ddsV[r]'(by rw [st_val dr hI (fun _ x => x.ddsV.length)]; exact hr) := by congr 1
          exact ⟨(t + 1) % stp.length, mod_lt _ (by omega), (hStepNext t ht).symm.trans ((step_v_eq (stp[t]'ht) hO hR (hFL.symm ▸ hrM)).trans (hG2.trans ((hG _ hr).trans hrE)))⟩
    obtain ⟨t, ht, htU⟩ := hExU
    have hUMod : (stp[t % stp.length]'(mod_lt t (hStpLen.symm ▸ hsP))).u = z := by
      have hEq : stp[t % stp.length]'(mod_lt t (hStpLen.symm ▸ hsP)) = stp[t]'ht := by congr 1; exact mod_eq_of_lt ht
      exact (congrArg CycleDDSStep.u hEq).trans htU
    exact mem_map.mpr ⟨t, mem_range.mpr (hStpLen.symm ▸ ht), by rw [hUMod]; exact List.Nodup.idxOf_getElem heD_nd v hvL⟩
  have hW0Ne (t) (ht : t < s) : W0.getD t 0 ≠ W0.getD ((t + 1) % s) 0 := fun heq => by
    rw [hW0At t ht, hW0At ((t + 1) % s) (mod_lt _ hsP)] at heq; have hN := hStepNext t (ht.trans_eq hStpLen.symm); simp only [hStpLen] at hN
    exact hStepNe t (ht.trans_eq hStpLen.symm) ((hIdxInj (hU_mem t (ht.trans_eq hStpLen.symm)) (hU_mem _ ((mod_lt _ hsP).trans_eq hStpLen.symm)) heq).trans hN.symm)
  have hW0DirNd : (walkDirEdges W0).Nodup := List.nodup_iff_injective_getElem.mpr fun ⟨t1, h1⟩ ⟨t2, h2⟩ heq => by
    simp only [walkDirEdges, length_map, length_range, hW0Len] at h1 h2; simp only [walkDirEdges, getElem_map, getElem_range, hW0Len, Prod.mk.injEq] at heq
    rw [hW0At t1 h1, hW0At t2 h2, hW0At ((t1 + 1) % s) (mod_lt _ hsP), hW0At ((t2 + 1) % s) (mod_lt _ hsP)] at heq
    have hN1 := hStepNext t1 (by omega); have hN2 := hStepNext t2 (by omega); simp only [hStpLen] at hN1 hN2
    exact Fin.ext (hFaceInj t1 t2 (by omega) (by omega) (directed_edge_unique D.normalizedCover _ _ _ (hStepDir t1 (by omega))
      (by rw [hN1.trans ((hIdxInj (hU_mem _ _) (hU_mem _ _) heq.2).trans hN2.symm), hIdxInj (hU_mem _ _) (hU_mem _ _) heq.1]; exact hStepDir t2 (by omega))))
  have hW0NoCross : hasCrossingList W0 = false := by
    by_contra hne; have hCr := Bool.eq_true_of_not_eq_false hne; unfold hasCrossingList at hCr
    simp only [hW0Len, any_eq_true, mem_range, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hCr
    obtain ⟨t1, ht1, t2, ht2, ⟨h12, hne21⟩, t3, ht3, ⟨h23, h31⟩, t4, ht4, h34, h42⟩ := hCr
    rw [hW0At t1 ht1, hW0At t2 ht2] at hne21; rw [hW0At t3 ht3, hW0At t1 ht1] at h31; rw [hW0At t4 ht4, hW0At t2 ht2] at h42
    have hOI := out_in_eq_clean dr hOther
    exact cycle_noncrossing dr.C dr.st dr.hS (by have := dr.hGe4; omega) dr.hNext dr.hPrev
      (fun c y hf hi => (hOI c y hf hi).1) (fun c y hf hi => (hOI c y hf hi).2) hMono (decide_eq_true_eq.mp h12) (decide_eq_true_eq.mp h23) (decide_eq_true_eq.mp h34) (by rw [hStpLen]; exact ht4)
      (hIdxInj (hU_mem t1 _) (hU_mem t3 _) h31.symm) (hIdxInj (hU_mem t2 _) (hU_mem t4 _) h42.symm) (fun h => hne21 (congrArg eD.idxOf h))
  have hW0Ow : validOnewayForF f W0 = true := by
    unfold validOnewayForF onewayCount; dsimp only
    by_cases hf0 : f = 0
    · rw [hf0]; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp hC; cases p with | mk u v =>
        obtain ⟨t, htR, hEq⟩ := mem_map.mp hp; have htL : t < s := hW0Len ▸ mem_range.mp htR
        rw [hW0Len, hW0At t htL, hW0At ((t + 1) % s) (mod_lt _ hsP), Prod.mk.injEq] at hEq
        have hNt := hStepNext t (htL.trans_eq hStpLen.symm); simp only [hStpLen] at hNt
        obtain ⟨fc2, hfc2, _⟩ := (dirRev_not_mem_iff ctx hIdxInj t (htL.trans_eq hStpLen.symm)).mp fun h => by
          change (!(walkDirEdges W0).contains (v, u)) = true at hC
          have hMR : (v, u) ∈ walkDirEdges W0 := by rw [← hEq.2, ← hEq.1, ← hNt]; exact h
          rw [contains_iff_mem.mpr hMR] at hC; cases hC
        exact Finset.card_ne_zero.mpr ⟨fc2, hfc2⟩ hf0
    · simp only [beq_false_of_ne hf0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      let allDE : Finset (D.Face × Finset (Fin D.m)) := (dddFaces D).biUnion fun fc => (fc.val.powersetCard 2).image (fc, ·)
      let shared := allDE.filter fun p => ∃ fc2 ∈ dddFaces D, fc2 ≠ p.1 ∧ p.2 ⊆ fc2.val
      have hAllCard : allDE.card = 3 * f := by
        rw [Finset.card_biUnion (fun a _ b _ hab => disjoint_left.mpr fun p h1 h2 => by obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hE⟩ := mem_image.mp h2; exact hab (congrArg Prod.fst hE).symm)]
        simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_powersetCard]
        rw [Finset.sum_congr rfl fun fc _ => by rw [fc.card], Finset.sum_const, smul_eq_mul, show Nat.choose 3 2 = 3 by decide, mul_comm]
      have hShLe : shared.card ≤ f * (f - 1) := by
        have hCard : shared.card ≤ (dddFaces D).offDiag.card := Finset.card_le_card_of_injOn
          (fun p => if h : ∃ fc2 ∈ dddFaces D, fc2 ≠ p.1 ∧ p.2 ⊆ fc2.val then (p.1, h.choose) else (p.1, p.1))
          (fun p hp => by have hP := Finset.mem_filter.mp hp; dsimp only; rw [dite_eq_left hP.2]; obtain ⟨_, hfc1, hpI⟩ := mem_biUnion.mp hP.1; obtain ⟨_, _, rfl⟩ := mem_image.mp hpI; exact mem_offDiag.mpr ⟨hfc1, hP.2.choose_spec.1, hP.2.choose_spec.2.1.symm⟩)
          (fun p1 hp1 p2 hp2 hEq => by
            have hP1 := Finset.mem_filter.mp hp1; have hP2 := Finset.mem_filter.mp hp2; dsimp only at hEq; rw [dite_eq_left hP1.2, dite_eq_left hP2.2] at hEq
            have hF1 : p1.1 = p2.1 := (Prod.mk.inj hEq).1; have hF2 : hP1.2.choose = hP2.2.choose := (Prod.mk.inj hEq).2
            obtain ⟨fc1, _, hp1I⟩ := mem_biUnion.mp hP1.1; obtain ⟨e1, he1, he1E⟩ := mem_image.mp hp1I
            obtain ⟨fc2, _, hp2I⟩ := mem_biUnion.mp hP2.1; obtain ⟨e2, he2, he2E⟩ := mem_image.mp hp2I
            have hFC1 : p1.1 = fc1 := (congrArg Prod.fst he1E).symm; have hFC2 : p2.1 = fc2 := (congrArg Prod.fst he2E).symm
            have hS1 : p1.2 = e1 := (congrArg Prod.snd he1E).symm; have hS2 : p2.2 = e2 := (congrArg Prod.snd he2E).symm
            refine Prod.ext hF1 (by
              rw [hS1, hS2]; by_contra hne
              have hSub : e1 ∪ e2 ⊆ p1.1.val ∩ hP1.2.choose.val := Finset.union_subset
                (Finset.subset_inter (hFC1.symm ▸ (mem_powersetCard.mp he1).1) (hS1 ▸ hP1.2.choose_spec.2.2))
                (Finset.subset_inter (hF1 ▸ hFC2.symm ▸ (mem_powersetCard.mp he2).1) (hF2 ▸ hS2 ▸ hP2.2.choose_spec.2.2))
              obtain ⟨x, hx, hnx⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun he => hne (eq_of_subset_of_card_le (Finset.subset_union_right.trans (by rw [← he])) (by rw [(mem_powersetCard.mp he1).2, (mem_powersetCard.mp he2).2])).symm⟩)
              have h3 : 3 ≤ (p1.1.val ∩ hP1.2.choose.val).card := (Nat.succ_le_of_lt ((mem_powersetCard.mp he1).2 ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun he => hnx (he ▸ hx)⟩))).trans (card_le_card hSub)
              exact hP1.2.choose_spec.2.1 (Subtype.ext ((eq_of_subset_of_card_le inter_subset_right (by rw [hP1.2.choose.card]; omega)).symm.trans (eq_of_subset_of_card_le inter_subset_left (by rw [p1.1.card]; omega))))))
        rwa [Finset.offDiag_card, show f * f - f = f * (f - 1) by cases f with | zero => simp | succ n => rw [Nat.mul_succ, Nat.add_sub_cancel, Nat.succ_sub_one]] at hCard
      have hPairDir (p : D.Face × Finset (Fin D.m)) (hp : p ∈ allDE) : ∃ a b, a ≠ b ∧ p.2 = {a, b} ∧ (a, b) ∈ directedEdges (positiveTriangle p.1) ∧ a ∈ p.1.val ∧ b ∈ p.1.val := by
        obtain ⟨fc, _, hpI⟩ := mem_biUnion.mp hp; obtain ⟨e, he, rfl⟩ := mem_image.mp hpI
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp he).2
        have hu : u ∈ fc.val := (mem_powersetCard.mp he).1 (Finset.mem_insert_self u {v}); have hv : v ∈ fc.val := (mem_powersetCard.mp he).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        rcases (directed_or_swap_iff _ (positiveTriangle fc) (positiveTriangle_valid D.normalizedCover fc) u v).mpr ⟨huv, (positiveTriangle_vertices fc) ▸ hu, (positiveTriangle_vertices fc) ▸ hv⟩ with h1|h2
        · exact ⟨u, v, huv, rfl, h1, hu, hv⟩
        · exact ⟨v, u, huv.symm, Finset.pair_comm u v, h2, hv, hu⟩
      let ow := (walkDirEdges W0).filter fun p => !(walkDirEdges W0).contains (p.2, p.1)
      have hOwGe : (allDE \ shared).card ≤ ow.toFinset.card := Finset.card_le_card_of_injOn
        (fun p => if h : ∃ a b, a ≠ b ∧ p.2 = {a, b} ∧ (a, b) ∈ directedEdges (positiveTriangle p.1) ∧ a ∈ p.1.val ∧ b ∈ p.1.val then (eD.idxOf h.choose, eD.idxOf h.choose_spec.choose) else (0, 0))
        (fun p hp => by
          obtain ⟨hpA, hpN⟩ := mem_sdiff.mp hp; have hEx := hPairDir p hpA; dsimp only; rw [dite_eq_left hEx]
          have ⟨hab, hSet, hDir, haF, hbF⟩ := hEx.choose_spec.choose_spec
          have hfc : p.1 ∈ dddFaces D := by obtain ⟨_, h, hpI⟩ := mem_biUnion.mp hpA; obtain ⟨_, _, hE⟩ := mem_image.mp hpI; rw [← congrArg Prod.fst hE]; exact h
          obtain ⟨fc2, hne2, ha2, hb2, hCls2, _⟩ := second_face_deep p.1 ((mem_dddFaces_iff D p.1).mp hfc haF) ((mem_dddFaces_iff D p.1).mp hfc hbF) hab haF hbF
          have hDds2 := hCls2.resolve_right fun hDdd2 => hpN (Finset.mem_filter.mpr ⟨hpA, fc2, hDdd2, hne2, by rw [hSet]; intro x hx; simp at hx; rcases hx with rfl|rfl <;> assumption⟩)
          have hDir2 := ((directed_or_swap_iff _ (positiveTriangle fc2) (positiveTriangle_valid D.normalizedCover fc2) _ _).mpr ⟨hab.symm, (positiveTriangle_vertices fc2) ▸ hb2, (positiveTriangle_vertices fc2) ▸ ha2⟩).resolve_right fun hR => hne2 (directed_edge_unique D.normalizedCover _ _ _ hR hDir)
          obtain ⟨t, ht, _, hUV⟩ := dds_step_of_face ctx hDds2 ((mem_dddFaces_iff D p.1).mp hfc haF) ((mem_dddFaces_iff D p.1).mp hfc hbF) hab ha2 hb2
          have ⟨hU, hV⟩ := hUV hDir2; have htL : t < s := ht.trans_eq hStpLen
          exact mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_map.mpr ⟨t, mem_range.mpr (by rw [hW0Len]; exact htL), by
            rw [hW0Len, hW0At t htL, hW0At ((t + 1) % s) (mod_lt _ hsP)]; have hNt := hStepNext t ht; simp only [hStpLen] at hNt; rw [← hNt, hU, hV]⟩,
            by simp only [Bool.not_eq_true', Bool.eq_false_iff]
               intro hm; exact (dirRev_not_mem_iff ctx hIdxInj t ht).mpr ⟨p.1, hfc, by rwa [hU], by rwa [hV]⟩ (by simpa [hU, hV] using hm)⟩))
        (fun p1 hp1 p2 hp2 hEq => by
          have h1 := hPairDir p1 (mem_sdiff.mp hp1).1; have h2 := hPairDir p2 (mem_sdiff.mp hp2).1; dsimp only at hEq; rw [dite_eq_left h1, dite_eq_left h2] at hEq
          have hD1 (p : D.Face × Finset (Fin D.m)) (hp : p ∈ allDE \ shared) {x} (hx : x ∈ p.1.val) : x ∈ DeepSites D := by
            obtain ⟨fc, h, hpI⟩ := mem_biUnion.mp (mem_sdiff.mp hp).1; obtain ⟨_, _, hE⟩ := mem_image.mp hpI; rw [(congrArg Prod.fst hE).symm] at hx; exact (mem_dddFaces_iff D fc).mp h hx
          have haE := hIdxInj (hD1 p1 hp1 h1.choose_spec.choose_spec.2.2.2.1) (hD1 p2 hp2 h2.choose_spec.choose_spec.2.2.2.1) (congrArg Prod.fst hEq)
          have hbE := hIdxInj (hD1 p1 hp1 h1.choose_spec.choose_spec.2.2.2.2) (hD1 p2 hp2 h2.choose_spec.choose_spec.2.2.2.2) (congrArg Prod.snd hEq)
          have ⟨_, hS1, hDir1, _, _⟩ := h1.choose_spec.choose_spec; have ⟨_, hS2, hDir2, _, _⟩ := h2.choose_spec.choose_spec
          have hPairEq : (h1.choose, h1.choose_spec.choose) = (h2.choose, h2.choose_spec.choose) := Prod.ext haE hbE
          have hDir2' : (h1.choose, h1.choose_spec.choose) ∈ directedEdges (positiveTriangle p2.1) := hPairEq.symm ▸ hDir2
          exact Prod.ext (directed_edge_unique D.normalizedCover p1.1 p2.1 _ hDir1 hDir2') (by rw [hS1, hS2]; exact congrArg (fun q => ({q.1, q.2} : Finset _)) hPairEq))
      have hOwLe : (allDE \ shared).card ≤ ow.length := hOwGe.trans ow.toFinset_card_le
      have hOwEq : ow.length = ((walkDirEdges W0).filter fun p => !(walkDirEdges W0).contains (p.2, p.1)).length := rfl
      rw [hOwEq] at hOwLe
      have hSplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : shared ⊆ allDE)
      have hfCases : f = 1 ∨ f = 2 ∨ f = 3 := by omega
      have h1' : (allDE \ shared).card + shared.card = 3 * f := hSplit.trans hAllCard
      rcases hfCases with h|h|h <;> (rw [h] at h1' hShLe; omega)
  have hCheck : (searchNCWalks d s).all (fun U => !validOnewayForF f U || isRotRelabelOfSome U (if d == 4 then d4WalkTemplates f else d5WalkTemplates f)) = true := by
    rcases hd with rfl|rfl
    · have hfLe2 : f ≤ 2 := by simpa using hFLe
      have hCases : f = 0 ∨ f = 1 ∨ f = 2 := by omega
      rcases hCases with hf|hf|hf <;> simp only [hf, hsEq]
      · exact d4_ncwalks_f0_ok
      · exact d4_ncwalks_f1_ok
      · exact d4_ncwalks_f2_ok
    · have hfLe3 : f ≤ 3 := by simpa using hFLe
      have hCases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
      rcases hCases with hf|hf|hf|hf <;> simp only [hf, hsEq]
      · exact d5_ncwalks_f0_ok
      · exact d5_ncwalks_f1_ok
      · exact d5_ncwalks_f2_ok
      · exact d5_ncwalks_f3_ok
  obtain ⟨sh, mp, T, hShLt, hTMem, hMpNd, hMpLen, hMpLt, hRelEq⟩ := walk_matches_template hdP hsP hCheck hW0Len ctx.hW0Lt hW0Surj hW0Ne hW0DirNd hW0NoCross hW0Ow
  obtain ⟨hTL0, hTLt0, hUAt0, hVAt0, _⟩ := walkCtx_stepMatch ctx sh mp T hShLt hMpNd hMpLen hMpLt hRelEq
  have hTEdge (u v) (hE : (u, v) ∈ walkDirEdges T) : u < d ∧ v < d ∧ VoronoiAdjacent D.center (eD.getD (mp.getD u 0) dflt) (eD.getD (mp.getD v 0) dflt) := by
    obtain ⟨k, hkR, hkE⟩ := mem_map.mp hE; have hkL : k < s := hTL0 ▸ mem_range.mp hkR; rw [hTL0, Prod.mk.injEq] at hkE
    have ⟨huf, hvf⟩ := hStepFH ((sh + k) % s) (by rw [hStpLen]; exact mod_lt _ hsP)
    have hU := (hUAt0 k hkL).trans (congrArg (fun v => eD.getD (mp.getD v 0) dflt) hkE.1)
    have hV := (hVAt0 k hkL).trans (congrArg (fun v => eD.getD (mp.getD v 0) dflt) hkE.2)
    rw [show ctx.stp[(sh + k) % s]'_ = ctx.step (sh + k) from rfl, hU] at huf; rw [hV] at hvf
    exact ⟨hkE.1 ▸ hTLt0 k hkL, hkE.2 ▸ hTLt0 _ (mod_lt _ hsP), adjacent_of_face D _ (by rw [← hU, ← hV]; exact hStepNe _ _) huf hvf⟩
  have hEsOk (ch es : List (Nat × Nat)) (hCh : ∀ e ∈ ch, e.1 < d ∧ e.2 < d ∧ VoronoiAdjacent D.center (eD.getD (mp.getD e.1 0) dflt) (eD.getD (mp.getD e.2 0) dflt))
      (hAll : es.all (fun p => (walkDirEdges T).contains p || (walkDirEdges T).contains (p.2, p.1) || ch.contains p || ch.contains (p.2, p.1)) = true) :
      ∀ p ∈ es, p.1 < d ∧ p.2 < d ∧ VoronoiAdjacent D.center (eD.getD (mp.getD p.1 0) dflt) (eD.getD (mp.getD p.2 0) dflt) := fun p hp => by
    have h := all_eq_true.mp hAll p hp; simp only [Bool.or_eq_true, contains_iff_mem] at h
    rcases h with ((h1|h2)|h3)|h4
    · exact hTEdge p.1 p.2 h1
    · exact let ⟨a, b, ha⟩ := hTEdge p.2 p.1 h2; ⟨b, a, ha.symm⟩
    · exact hCh p h3
    · exact let ⟨a, b, ha⟩ := hCh (p.2, p.1) h4; ⟨b, a, ha.symm⟩
  have hDo0 (dInt es) (hf0 : f = 0) (hDI : (List.range d).all (fun v => dInt.getD v 0 == T.count v) = true)
      (hEO : es.all (fun p => (walkDirEdges T).contains p || (walkDirEdges T).contains (p.2, p.1)) = true)
      (hSub : ∀ L ∈ enumWalkHShells d T dInt es K' dMin dMax noAdj44 false, L ∈ target) :=
    eval_aligned_of_steps hT hm30 dr ctx hD hCLen hdP hsGeD hDeg noAdj44 hNoAdj sh mp T dInt es hShLt hMpNd hMpLen hMpLt hRelEq
      (fun v hv => by unfold deepDddCount; rw [Nat.eq_zero_of_le_zero ((card_le_card inter_subset_right).trans hf0.le), Nat.add_zero]; exact beq_iff_eq.mp (all_eq_true.mp hDI v (mem_range.mpr hv)))
      (hEsOk [] es (by simp) (by simpa using hEO)) hSub
  have hDoF (p : List Nat × List (Nat × Nat)) (dInt es) (hDP : ∀ v < d, deepDddCount D (eD.getD (mp.getD v 0) dflt) = p.1.getD v 0)
      (hEP : ∀ e ∈ p.2, e.1 < d ∧ e.2 < d ∧ VoronoiAdjacent D.center (eD.getD (mp.getD e.1 0) dflt) (eD.getD (mp.getD e.2 0) dflt))
      (hDI : (List.range d).all (fun v => dInt.getD v 0 == T.count v + p.1.getD v 0) = true)
      (hEO : es.all (fun q => (walkDirEdges T).contains q || (walkDirEdges T).contains (q.2, q.1) || p.2.contains q || p.2.contains (q.2, q.1)) = true)
      (hSub : ∀ L ∈ enumWalkHShells d T dInt es K' dMin dMax noAdj44 false, L ∈ target) :=
    eval_aligned_of_steps hT hm30 dr ctx hD hCLen hdP hsGeD hDeg noAdj44 hNoAdj sh mp T dInt es hShLt hMpNd hMpLen hMpLt hRelEq
      (fun v hv => by rw [hDP v hv]; exact beq_iff_eq.mp (all_eq_true.mp hDI v (mem_range.mpr hv))) (hEsOk p.2 es hEP hEO) hSub
  have hDoShift (sh2) (hSh2 : sh2 < d) (hSCyc : T = List.range d) (p : List Nat × List (Nat × Nat)) (dInt es)
      (hDP : ∀ v < d, deepDddCount D (eD.getD (mp.getD v 0) dflt) = p.1.getD v 0)
      (hEP : ∀ e ∈ p.2, e.1 < d ∧ e.2 < d ∧ VoronoiAdjacent D.center (eD.getD (mp.getD e.1 0) dflt) (eD.getD (mp.getD e.2 0) dflt))
      (hDI : (List.range d).all (fun v => dInt.getD v 0 == T.count v + p.1.getD ((v + sh2) % d) 0) = true)
      (hEO : es.all (fun q => let a := (q.1 + sh2) % d; let b := (q.2 + sh2) % d
        q.1 < d && q.2 < d && ((walkDirEdges T).contains (a, b) || (walkDirEdges T).contains (b, a) || p.2.contains (a, b) || p.2.contains (b, a))) = true)
      (hSub : ∀ L ∈ enumWalkHShells d T dInt es K' dMin dMax noAdj44 false, L ∈ target) := by
    let mp' := (List.range d).map fun x => mp.getD ((x + sh2) % d) 0
    have hEqS : s = d := by simpa [hSCyc] using hTL0.symm
    have hNd' : mp'.Nodup := (List.nodup_map_iff_inj_on nodup_range).mpr fun x hx y hy hE => by
      rw [getD0 (by rw [hMpLen]; exact mod_lt _ hdP), getD0 (by rw [hMpLen]; exact mod_lt _ hdP)] at hE
      exact mod_add_cancel' (mem_range.mp hx) (mem_range.mp hy) (by have h := (List.Nodup.getElem_inj_iff hMpNd).mp hE; rw [Nat.add_comm sh2 x, Nat.add_comm sh2 y]; exact h)
    have hZ (v) (hv : v < d) : eD.getD (mp'.getD v 0) dflt = eD.getD (mp.getD ((v + sh2) % d) 0) dflt := by congr 1; simp [mp', List.getD, hv]
    have hRotLen (r) : (W0.drop r ++ W0.take r).length = s := by simp [hW0Len]; omega
    have hRel' : (W0.drop ((sh + sh2) % s) ++ W0.take ((sh + sh2) % s)).map mp'.idxOf = T :=
      List.ext_getElem (by rw [length_map, hRotLen, hTL0]) fun k hk1 hk2 => by
        have hK : k < d := by simpa [hSCyc] using hk2
        have hKL : k < (W0.drop ((sh + sh2) % s) ++ W0.take ((sh + sh2) % s)).length := by rw [hRotLen, hEqS]; exact hK
        have hR : (W0.drop ((sh + sh2) % s) ++ W0.take ((sh + sh2) % s))[k]'hKL = W0.getD ((sh + (k + sh2) % d) % s) 0 := by
          rw [← getD0 hKL, walkCtx_rotAt ctx _ k (mod_lt _ hsP) (by rw [hEqS]; exact hK)]
          congr 1; rw [Nat.mod_add_mod, Nat.add_assoc, show sh2 + k = k + sh2 by omega, hEqS, Nat.add_mod_mod]
        have hW := congrArg (fun xs => xs.getD ((k + sh2) % d) 0) hRelEq
        rw [getD0 (by rw [length_map, hRotLen, hEqS]; exact mod_lt _ hdP), getElem_map,
            ← getD0 (by rw [hRotLen, hEqS]; exact mod_lt _ hdP), walkCtx_rotAt ctx sh _ hShLt (by rw [hEqS]; exact mod_lt _ hdP)] at hW
        have hTAt : T.getD ((k + sh2) % d) 0 = (k + sh2) % d := by
          rw [hSCyc, getD0 (by rw [length_range]; exact mod_lt _ hdP), getElem_range]
        rw [hTAt] at hW
        have hMemW : W0.getD ((sh + (k + sh2) % d) % s) 0 ∈ mp :=
          (walkCtx_zOf ctx mp hMpNd hMpLen hMpLt).1 _ (ctx.hW0Lt _ (by rw [getD0 (by rw [hW0Len]; exact mod_lt _ hsP)]; exact getElem_mem _))
        have hEl : mp'[k]'(by simp [mp', hK]) = W0.getD ((sh + (k + sh2) % d) % s) 0 := by
          simp only [mp', getElem_map, getElem_range]
          rw [getD0 (by rw [hMpLen]; exact mod_lt (k + sh2) hdP)]
          have hIdxLt : mp.idxOf (W0.getD ((sh + (k + sh2) % d) % s) 0) < mp.length := List.idxOf_lt_length_of_mem hMemW
          exact (by congr 1; exact hW.symm : mp[(k + sh2) % d]'(by rw [hMpLen]; exact mod_lt (k + sh2) hdP) = mp[mp.idxOf (W0.getD ((sh + (k + sh2) % d) % s) 0)]'hIdxLt).trans (List.getElem_idxOf hIdxLt)
        rw [getElem_map]
        have hTK : T[k]'hk2 = k := by rw [← getD0 hk2, hSCyc, getD0 (by rw [length_range]; exact hK), getElem_range]
        exact (congrArg mp'.idxOf (hR.trans hEl.symm)).trans ((List.Nodup.idxOf_getElem hNd' k (by simp [mp', hK])).trans hTK.symm)
    exact eval_aligned_of_steps hT hm30 dr ctx hD hCLen hdP hsGeD hDeg noAdj44 hNoAdj ((sh + sh2) % s) mp' T dInt es (mod_lt _ hsP) hNd' (by simp [mp'])
      (fun x hx => by obtain ⟨_, _, rfl⟩ := mem_map.mp hx; rw [getD0 (by rw [hMpLen]; exact mod_lt _ hdP)]; exact hMpLt _ (getElem_mem _)) hRel'
      (fun v hv => by rw [hZ v hv, hDP _ (mod_lt _ hdP)]; exact beq_iff_eq.mp (all_eq_true.mp hDI v (mem_range.mpr hv)))
      (fun q hq => by
        have h := all_eq_true.mp hEO q hq; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, contains_iff_mem] at h
        refine ⟨h.1.1, h.1.2, ?_⟩; rw [hZ q.1 h.1.1, hZ q.2 h.1.2]
        rcases h.2 with ((h1|h2)|h3)|h4
        · exact (hTEdge _ _ h1).2.2
        · exact (hTEdge _ _ h2).2.2.symm
        · exact (hEP _ h3).2.2
        · exact (hEP _ h4).2.2.symm) hSub
  have hIn4 {T' dInt es} (h4 : d = 4) (hIn : (T', dInt, es) ∈ d4Specs f) : ∀ L ∈ enumWalkHShells 4 T' dInt es K' dMin dMax noAdj44 false, L ∈ target :=
    fun L hL => hTargetSub L (by simp only [h4, ↓reduceIte]; unfold enumD4ByF; rw [mem_eraseDups, mem_flatMap]; exact ⟨_, hIn, hL⟩)
  rcases hd with rfl|rfl
  · simp only [beq_self_eq_true, ↓reduceIte] at hTMem; have hfLe2 : f ≤ 2 := by simpa using hFLe
    have hFC : f = 0 ∨ f = 1 ∨ f = 2 := by omega
    rcases hFC with hf|hf|hf
    · rw [hf] at hTMem; simp only [d4WalkTemplates, mem_cons, List.not_mem_nil, or_false] at hTMem; rcases hTMem with rfl|rfl
      · exact hDo0 [3,1,1,1] [(0,1),(0,2),(0,3)] hf (by decide) (by decide) (hIn4 rfl (by simp [d4Specs, hf]))
      · exact hDo0 [2,1,2,1] [(0,1),(0,2),(2,3)] hf (by decide) (by decide) (hIn4 rfl (by simp [d4Specs, hf]))
    · rw [hf] at hTMem; simp only [d4WalkTemplates, List.mem_singleton] at hTMem; subst hTMem
      obtain ⟨p, hp, hDP, hEP⟩ := ddd_classify_of_steps ctx hf (by decide) hIdxInj sh mp _ hShLt hMpNd hMpLen hMpLt hRelEq _ d4_f1_ddd_ok
      simp only [List.mem_singleton] at hp; subst hp
      exact hDoF _ [3,1,2,2] [(0,1),(0,2),(0,3),(2,3)] hDP hEP (by decide) (by decide) (hIn4 rfl (by simp [d4Specs, hf]))
    · rw [hf] at hTMem; simp only [d4WalkTemplates, List.mem_singleton] at hTMem; subst hTMem
      obtain ⟨p, hp, hDP, hEP⟩ := ddd_classify_of_steps ctx hf (by decide) hIdxInj sh mp _ hShLt hMpNd hMpLen hMpLt hRelEq _ d4_f2_ddd_ok
      simp only [mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl
      · exact hDoF _ [3,2,3,2] [(0,1),(1,2),(2,3),(0,3),(0,2)] hDP hEP (by decide) (by decide) (hIn4 rfl (by simp [d4Specs, hf]))
      · exact hDoShift 1 (by decide) (by decide) _ [3,2,3,2] [(0,1),(1,2),(2,3),(0,3),(0,2)] hDP hEP (by decide) (by decide) (hIn4 rfl (by simp [d4Specs, hf]))
  · have h5c := hD5 rfl; simp only [show (5 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte] at hTMem; have hfLe3 : f ≤ 3 := by simpa using hFLe
    have hIn5 {T' dInt es} (hIn : (T', dInt, es) ∈ d5Specs f) : ∀ L ∈ enumWalkHShells 5 T' dInt es K' dMin dMax noAdj44 false, L ∈ target :=
      fun L hL => hTargetSub L (by
        simp only [show ¬(5 = 4) by decide, ↓reduceIte]
        have hM : L ∈ enumD5ByF f K' dMin dMax noAdj44 := by unfold enumD5ByF; rw [mem_eraseDups, mem_flatMap]; exact ⟨_, hIn, hL⟩
        split_ifs with hSp
        · exact List.mem_append_left _ (by obtain ⟨h1, _, h3, h4, h5, h6⟩ := hSp; rw [h1, h3, h4, h5, h6] at hM; exact hM)
        · exact hM)
    have hFC : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
    rcases hFC with hf|hf|hf|hf
    · rw [hf] at hTMem; simp only [d5WalkTemplates, mem_cons, List.not_mem_nil, or_false] at hTMem; rcases hTMem with rfl|rfl|rfl
      · exact hDo0 [4,1,1,1,1] [(0,1),(0,2),(0,3),(0,4)] hf (by decide) (by decide) (hIn5 (by simp [d5Specs, hf]))
      · exact hDo0 [3,1,1,2,1] [(0,1),(0,2),(0,3),(3,4)] hf (by decide) (by decide) (hIn5 (by simp [d5Specs, hf]))
      · exact hDo0 [2,1,2,2,1] [(0,1),(0,2),(2,3),(3,4)] hf (by decide) (by decide) (hIn5 (by simp [d5Specs, hf]))
    · rw [hf] at hTMem; simp only [d5WalkTemplates, mem_cons, List.not_mem_nil, or_false] at hTMem; rcases hTMem with rfl|rfl|rfl
      · obtain ⟨p, hp, hDP, hEP⟩ := ddd_classify_of_steps ctx hf (by decide) hIdxInj sh mp _ hShLt hMpNd hMpLen hMpLt hRelEq _ d5_f1_a_ddd_ok
        simp only [List.mem_singleton] at hp; subst hp
        exact hDoF _ [4,1,1,2,2] [(0,1),(0,2),(0,3),(0,4),(3,4)] hDP hEP (by decide) (by decide) (hIn5 (by simp [d5Specs, hf]))
      · obtain ⟨p, hp, hDP, hEP⟩ := ddd_classify_of_steps ctx hf (by decide) hIdxInj sh mp _ hShLt hMpNd hMpLen hMpLt hRelEq _ d5_f1_b_ddd_ok
        simp only [List.mem_singleton] at hp; subst hp
        exact hDoF _ [3,1,3,1,2] [(0,1),(0,2),(0,4),(2,3),(2,4)] hDP hEP (by decide) (by decide) (hIn5 (by simp [d5Specs, hf]))
      · obtain ⟨p, hp, hDP, hEP⟩ := ddd_classify_of_steps ctx hf (by decide) hIdxInj sh mp _ hShLt hMpNd hMpLen hMpLt hRelEq _ d5_f1_c_ddd_ok
        simp only [List.mem_singleton] at hp; subst hp; obtain ⟨hK9, hMn4, hMx9, hNA1⟩ := h5c hf; subst hK9; subst hMn4; subst hMx9; subst hNA1
        exact hDoF _ [2,1,3,2,2] [(0,1),(0,2),(2,3),(2,4),(3,4)] hDP hEP (by decide) (by decide) (fun L hL => hTargetSub L (by simp only [show ¬(5 = 4) by decide, hf, and_self, ↓reduceIte, mem_append]; exact Or.inr hL))
    · rw [hf] at hTMem; simp only [d5WalkTemplates, mem_cons, List.not_mem_nil, or_false] at hTMem; rcases hTMem with rfl|rfl
      · obtain ⟨p, hp, hDP, hEP⟩ := ddd_classify_of_steps ctx hf (by decide) hIdxInj sh mp _ hShLt hMpNd hMpLen hMpLt hRelEq _ d5_f2_a_ddd_ok
        simp only [mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl
        · exact hDoF _ [4,1,2,3,2] [(0,1),(0,2),(0,3),(0,4),(2,3),(3,4)] hDP hEP (by decide) (by decide) (hIn5 (by simp [d5Specs, hf]))
        · exact hDoF _ [3,1,3,2,3] [(0,1),(0,2),(0,4),(2,3),(2,4),(3,4)] hDP hEP (by decide) (by decide) (hIn5 (by simp [d5Specs, hf]))
      · obtain ⟨p, hp, hDP, hEP⟩ := ddd_classify_of_steps ctx hf (by decide) hIdxInj sh mp _ hShLt hMpNd hMpLen hMpLt hRelEq _ d5_f2_b_ddd_ok
        simp only [List.mem_singleton] at hp; subst hp
        exact hDoF _ [4,2,2,2,2] [(0,1),(0,2),(1,2),(0,3),(0,4),(3,4)] hDP hEP (by decide) (by decide) (hIn5 (by simp [d5Specs, hf]))
    · rw [hf] at hTMem; simp only [d5WalkTemplates, List.mem_singleton] at hTMem; subst hTMem
      obtain ⟨p, hp, hDP, hEP⟩ := ddd_classify_of_steps ctx hf (by decide) hIdxInj sh mp _ hShLt hMpNd hMpLen hMpLt hRelEq _ d5_f3_ddd_ok
      have hS5 (k) (hk : k < 5) (hDI : (List.range 5).all (fun v => [4,2,3,3,2].getD v 0 == [0,1,2,3,4].count v + p.1.getD ((v + k) % 5) 0) = true)
          (hEO : ([(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4)] : List (Nat × Nat)).all (fun q => let a := (q.1 + k) % 5; let b := (q.2 + k) % 5
            q.1 < 5 && q.2 < 5 && ((walkDirEdges [0,1,2,3,4]).contains (a, b) || (walkDirEdges [0,1,2,3,4]).contains (b, a) || p.2.contains (a, b) || p.2.contains (b, a))) = true) :=
        hDoShift k hk (by decide) p [4,2,3,3,2] [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4)] hDP hEP hDI hEO (hIn5 (by simp [d5Specs, hf]))
      simp only [mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl
      · exact hS5 0 (by decide) (by decide) (by decide)
      · exact hS5 1 (by decide) (by decide) (by decide)
      · exact hS5 2 (by decide) (by decide) (by decide)
      · exact hS5 3 (by decide) (by decide) (by decide)
      · exact hS5 4 (by decide) (by decide) (by decide)

private lemma rot_canon_eq {D : RVC} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {K : Nat} (hK : shellCount D = K) (hKP : 0 < K) {dr : RingData D} (hCLen : dr.C.length = K)
    {s0 p0 : Nat} {L : List Nat} (hLLen : L.length = K)
    (hGet : ∀ j < K, (cHS D hT ha0 hK 0 false).getD j 0 = 3 + (dr.stAt (s0 + j)).ddsF.length)
    (hLVal : ∀ t < K, 3 + (dr.stAt (p0 + t)).ddsF.length = L.getD t 0) :
    canonHShell (cHS D hT ha0 hK 0 false) = canonHShell L.toArray := by
  have hSz : (cHS D hT ha0 hK 0 false).size = K := by simp [cHS, DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
  exact canonHShell_eq_of_rot (by omega) (by omega) ⟨(s0 + K - p0 % K) % K, by rw [hSz]; exact mod_lt _ hKP, fun j hj => by
    rw [hSz] at hj ⊢; rw [hGet j hj]
    have hModK : (s0 + j) % K = (p0 + ((s0 + K - p0 % K) % K + j) % K) % K := by
      rw [add_mod_mod, ← mod_add_mod p0, show p0 % K + ((s0 + K - p0 % K) % K + j) = (s0 + K - p0 % K) % K + (p0 % K + j) by omega,
          mod_add_mod, show s0 + K - p0 % K + (p0 % K + j) = s0 + j + K by have := mod_lt p0 hKP; omega, add_mod_right]
    rw [st_val dr (dr.fin_eq ((congrArg (fun m => (s0 + j) % m) hCLen).trans (hModK.trans (congrArg (fun m => (p0 + ((s0 + K - p0 % K) % K + j) % K) % m) hCLen.symm)))) (fun _ x => x.ddsF.length)]
    exact hLVal _ (mod_lt _ hKP)⟩

private theorem clean_d4_mem {D : RVC} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    (hm30 : D.m = 30) {K : Nat} (hK : shellCount D = K) (hKP : 0 < K) (hd : deepCount D = 4)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0) (he1 : singleEarCount D = 0)
    (hq0 : quadCapCount D = 0) (hDegMax : ∀ z ∈ DeepSites D, siteDegree D z ≤ 9) :
    canonHShell (cHS D hT ha0 hK 0 false) ∈ enumD4Clean K 4 9 := by
  obtain ⟨dr, hCLen, s0, hOther, hGet⟩ := clean_ring_of_skel D hT ha0 hm30 hc1 hc2 he1 hq0 hK
  obtain ⟨p0, L, hLLen, hLVal, hMem⟩ := d45_clean_profile D hT hm30 dr hOther (Or.inl rfl) hd hCLen
    (d4_ddd_le_two D hT hm30 hd) (fun z hz => ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), hDegMax z hz⟩)
    false (by simp) (by simp) (target := enumD4Clean K 4 9) (fun L hL => by
      have hF2 := d4_ddd_le_two D hT hm30 hd; unfold enumD4Clean; rw [mem_eraseDups]; interval_cases (dddFaces D).card
      · exact List.mem_append_left _ (List.mem_append_left _ hL)
      · exact List.mem_append_left _ (List.mem_append_right _ hL)
      · exact List.mem_append_right _ hL)
  exact rot_canon_eq hK hKP hCLen hLLen hGet hLVal ▸ hMem

theorem md25_mem_unconditional (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (_ : D.B = 16) (hK : shellCount D = 10) (hd : deepCount D = 4)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0) (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hDegMax : ∀ z ∈ DeepSites D, siteDegree D z ≤ 9) :
    canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) ∈ enumD4Clean 10 4 9 :=
  clean_d4_mem hm30 hK (by decide) hd hc1 hc2 he1 hq0 hDegMax

theorem md70_mem_unconditional (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (_ : D.B = 17) (hK : shellCount D = 9) (hd : deepCount D = 4)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0) (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hDegMax : ∀ z ∈ DeepSites D, siteDegree D z ≤ 9) :
    canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) ∈ enumD4Clean 9 4 9 :=
  clean_d4_mem hm30 hK (by decide) hd hc1 hc2 he1 hq0 hDegMax

private lemma mem_enumD5Clean_of_f (f K' dMin dMax : Nat) (noAdj : Bool) (hf : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3)
    {L : List Nat} (hL : L ∈ enumD5ByF f K' dMin dMax noAdj) : L ∈ enumD5Clean K' dMin dMax noAdj := by
  unfold enumD5Clean; rw [mem_eraseDups]
  rcases hf with rfl|rfl|rfl|rfl
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hL))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hL))
  · exact List.mem_append_left _ (List.mem_append_right _ hL)
  · exact List.mem_append_right _ hL

private lemma md28_sub (f : Nat) (hf : f ≤ 3) {L : List Nat}
    (hL : L ∈ (if (5 : Nat) = 4 then enumD4ByF f 9 4 9 true false
      else if f = 1 ∧ (5 : Nat) = 5 ∧ (9 : Nat) = 9 ∧ (4 : Nat) = 4 ∧ (9 : Nat) = 9 ∧ true = true then
        enumD5ByF 1 9 4 9 true ++ d5F1CFixedHShells
      else enumD5ByF f 9 4 9 true)) :
    L ∈ enumD5Clean 9 4 9 true := by
  rw [ite_eq_right (by decide : ¬((5 : Nat) = 4))] at hL
  by_cases h1 : f = 1
  · rw [h1, ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, List.mem_append] at hL
    exact hL.elim (mem_enumD5Clean_of_f 1 9 4 9 true (Or.inr (Or.inl rfl)))
      (fun h2 => contains_iff_mem.mp (all_eq_true.mp d5_f1_c_fixed_subset_enumD5Clean L h2))
  · rw [ite_eq_right (fun h => h1 h.1)] at hL
    exact mem_enumD5Clean_of_f f 9 4 9 true (by omega) hL

private theorem clean_d5_mem {D : RVC} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    (hm30 : D.m = 30) {K : Nat} (hK : shellCount D = K) (hKP : 0 < K) (hd : deepCount D = 5)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0) (he1 : singleEarCount D = 0)
    (hq0 : quadCapCount D = 0) (hf3 : (dddFaces D).card ≤ 3) (hDegMax : ∀ z ∈ DeepSites D, siteDegree D z ≤ 9)
    (hNoAdj : ∀ d1 ∈ DeepSites D, ∀ d2 ∈ DeepSites D, VoronoiAdjacent D.center d1 d2 → siteDegree D d1 = 4 → siteDegree D d2 = 4 → False)
    {target : List (List Nat)}
    (hD5 : (dddFaces D).card = 1 → K = 9 ∧ (4 : Nat) = 4 ∧ (9 : Nat) = 9 ∧ true = true)
    (hSub : ∀ L ∈ (if (5 : Nat) = 4 then enumD4ByF (dddFaces D).card K 4 9 true false
      else if (dddFaces D).card = 1 ∧ (5 : Nat) = 5 ∧ K = 9 ∧ (4 : Nat) = 4 ∧ (9 : Nat) = 9 ∧ true = true then
        enumD5ByF 1 9 4 9 true ++ d5F1CFixedHShells
      else enumD5ByF (dddFaces D).card K 4 9 true), L ∈ target) :
    canonHShell (cHS D hT ha0 hK 0 false) ∈ target := by
  obtain ⟨dr, hCLen, s0, hOther, hGet⟩ := clean_ring_of_skel D hT ha0 hm30 hc1 hc2 he1 hq0 hK
  obtain ⟨p0, L, hLLen, hLVal, hMem⟩ := d45_clean_profile D hT hm30 dr hOther (Or.inr rfl) hd hCLen hf3
    (fun z hz => ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), hDegMax z hz⟩)
    true (fun _ => hNoAdj) (fun _ h1 => hD5 h1) hSub
  exact (rot_canon_eq hK hKP hCLen hLLen hGet hLVal).symm ▸ hMem

theorem md28_mem_unconditional (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (_ : D.B = 16) (hK : shellCount D = 9) (hd : deepCount D = 5)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0) (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hf3 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card ≤ 3) (hDegMax : ∀ z ∈ DeepSites D, siteDegree D z ≤ 9)
    (hNoAdj : ∀ d1 ∈ DeepSites D, ∀ d2 ∈ DeepSites D, VoronoiAdjacent D.center d1 d2 → siteDegree D d1 = 4 → siteDegree D d2 = 4 → False) :
    canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) ∈ enumD5Clean 9 4 9 true :=
  clean_d5_mem hm30 hK (by decide) hd hc1 hc2 he1 hq0 hf3 hDegMax hNoAdj (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ hL => md28_sub (dddFaces D).card hf3 hL)

private lemma box_bkd {D : RVC} {box : DomainBox} {e : K3TreeSubBoxEntry} {pi Bexp Kexp Dexp : Nat}
    (hInBox : extractDomainPoint D ∈ box) (hIdxLe : ∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size)
    (hReal : ∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true) (hPi : pi ∈ e.ptreeIdxs)
    (hOk : (match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | some b => b.dom.B == Bexp && b.dom.K == Kexp && b.dom.d == Dexp | none => false) = true) :
    D.B = Bexp ∧ shellCount D = Kexp ∧ deepCount D = Dexp ∧ box.B.lo = Bexp ∧ box.K.lo = Kexp ∧ box.d.lo = Dexp := by
  have hL := hIdxLe pi hPi; rw [Array.getElem?_eq_getElem hL, Option.bind_some] at hOk
  cases hD : decodePartitionTreeBundleFromPayload (PartitionTree.ptreePayloads[pi]'hL) with
  | none => rw [hD] at hOk; cases hOk
  | some b =>
    simp only [hD, Bool.and_eq_true, beq_iff_eq] at hOk
    have hS := k3TreePTreeReal_sound (hReal pi hPi) hL rfl hD; have hp := domainPoint_mem_props hInBox
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma box_ctx {D : RVC} {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Tree) (hInBox : extractDomainPoint D ∈ box) :
    attachedLeafCount D = 0 ∧ D.m = 30 ∧ singleEarCount D = 0 ∧ quadCapCount D = 0 ∧
    (box.f.lo ≤ (dddFaceCount D : Int) ∧ (dddFaceCount D : Int) ≤ box.f.hi) ∧
    (box.B.lo = 16 ∧ box.K.lo = 12 ∨ box.B.lo = 16 ∧ box.K.lo = 11 ∨ box.B.lo = 17 ∧ box.K.lo = 10 ∨
      box.B.lo = 18 ∧ box.K.lo = 9 ∧ box.gTip.hi = 0 ∨ box.d.lo = 4 ∧ box.gTip.hi = 0 ∨ box.d.lo = 5 →
      singlePocketCount D = 0 ∧ doublePocketCount D = 0) ∧
    (box.B.lo = 18 ∧ box.K.lo = 9 ∧ box.gTip.hi = 3 → singlePocketCount D = 1 ∧ doublePocketCount D = 0) := by
  have hp := domainPoint_mem_props hInBox; have hf := ((DomainBox.mem_iff _ _).mp hInBox).2.2.2.2.2.2.2.2.2.2.2.1
  simp only [IntInterval.mem, extractDomainPoint, Bool.and_eq_true] at hf
  have h1 := all_eq_true.mp k3Tree_actual_box_counts_ok (spec, box) hMem
  have h2 := all_eq_true.mp k3Tree_higherD_box_counts_ok (spec, box) hMem
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
  refine ⟨attachedLeafCount_zero_of_domainBox hInBox (k3Tree_subBox_params hMem).1, by rcases hp.1 with ⟨_, _⟩; omega,
    by rcases hp.2.2.2.2.1 with ⟨_, _⟩; omega, by rcases hp.2.2.2.2.2.1 with ⟨_, _⟩; omega,
    ⟨of_decide_eq_true hf.1, of_decide_eq_true hf.2⟩, fun h => ?_, fun h => ?_⟩
  · rcases hp.2.2.2.2.2.2.2.1 with ⟨_, _⟩; rcases hp.2.2.2.2.2.2.2.2.1 with ⟨_, _⟩
    rcases h with ⟨a, b⟩|⟨a, b⟩|⟨a, b⟩|⟨a, b, c⟩|⟨a, b⟩|a <;> simp [*] at h1 h2 <;> exact ⟨by omega, by omega⟩
  · rcases hp.2.2.2.2.2.2.2.1 with ⟨_, _⟩; rcases hp.2.2.2.2.2.2.2.2.1 with ⟨_, _⟩
    simp [h.1, h.2.1, h.2.2] at h1; exact ⟨by omega, by omega⟩

/-- `100%` unconditional catalog alignment for ALL `md[25, 28, 70]` sub-boxes (`0` open hyps!). -/
theorem k3TreeHigherDCatalog_md25_28_70_unconditional
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Tree) (hInBox : extractDomainPoint D ∈ box)
    (iCell : Nat) (e : K3TreeSubBoxEntry) (he : e ∈ k3TreeSubBoxTable) (hMatch : treeEntryMatchesBox e iCell box = true)
    (hIdxLe : ∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size) (hReal : ∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true)
    (hCell : e.cellIdx ∈ [25, 28, 70]) : Nonempty (K3TreeCatalogRow D hT box hInBox (k3Tree_subBox_params hMem).1 e hIdxLe hReal) := by
  obtain ⟨ha0, hm30, he1_0, hq0_0, hfMem, hC0, _⟩ := box_ctx hMem hInBox
  have hCaps := deep_star_deg_cap_unconditional_of_cover D hT hm30; have hFC := dddFaces_card_eq_dddFaceCount D
  have hBM := hMatch; unfold treeEntryMatchesBox at hBM; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBM
  have hGTip := hBM.1.1.1.1.1.1.1.1.1.2.symm; have hFHi := hBM.1.1.1.1.1.1.1.2.symm
  have hCases :
      e = ⟨25,0,3,0,0,0,2,RegimeSet.bhOnly,[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2],[0,15,16],[]⟩ ∨
      e = ⟨25,0,3,0,0,0,2,RegimeSet.zOnly,[12,13,14,15,16,17,18,19],[3,4],[],[]⟩ ∨
      e = ⟨28,0,3,0,0,0,3,RegimeSet.bhOnly,[24],[],[],[]⟩ ∨ e = ⟨28,0,3,0,0,0,3,RegimeSet.zOnly,[25],[],[],[]⟩ ∨
      e = ⟨70,0,3,0,0,0,2,RegimeSet.bhOnly,[39,40,41,42,43],[5,6,7,8,9,10,11,12,13],[14],[]⟩ ∨
      e = ⟨70,0,3,0,0,0,2,RegimeSet.zOnly,[44,45,46],[9],[],[]⟩ := by
    simp only [k3TreeSubBoxTable, mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | (exfalso; revert hCell; decide) | simp
  rcases hCases with rfl|rfl|rfl|rfl|rfl|rfl
  · have ⟨hB,hK,hd,_,_,hdL⟩ := box_bkd (pi := 0) (Bexp := 16) (Kexp := 10) (Dexp := 4) hInBox hIdxLe hReal (by simp) (by native_decide)
    have ⟨c1,c2⟩ := hC0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdL, hGTip⟩)))))
    exact ⟨mkHigherDCatalogRow (fun _ h => h) (by decide) md25_bh_catalog_covers_enumD4_ok hK (by decide) (md25_mem_unconditional D hT ha0 hm30 hB hK hd c1 c2 he1_0 hq0_0 (hCaps.2.1 hB he1_0))⟩
  · have ⟨hB,hK,hd,_,_,hdL⟩ := box_bkd (pi := 12) (Bexp := 16) (Kexp := 10) (Dexp := 4) hInBox hIdxLe hReal (by simp) (by native_decide)
    have ⟨c1,c2⟩ := hC0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdL, hGTip⟩)))))
    exact ⟨mkHigherDCatalogRow (fun _ h => h) (by decide) md25_z_catalog_covers_enumD4_ok hK (by decide) (md25_mem_unconditional D hT ha0 hm30 hB hK hd c1 c2 he1_0 hq0_0 (hCaps.2.1 hB he1_0))⟩
  · have ⟨hB,hK,hd,_,_,hdL⟩ := box_bkd (pi := 24) (Bexp := 16) (Kexp := 9) (Dexp := 5) hInBox hIdxLe hReal (by simp) (by native_decide)
    have ⟨c1,c2⟩ := hC0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hdL)))))
    exact ⟨mkHigherDCatalogRow (fun _ h => h) (by decide) md28_bh_catalog_covers_enumD5_ok hK (by decide) (md28_mem_unconditional D hT ha0 hm30 hB hK hd c1 c2 he1_0 hq0_0 (by dsimp at hFHi; omega) (hCaps.2.1 hB he1_0) (fun _ h1 _ h2 ha g1 g2 => unconditional_b16_no_adjacent_deg4_deep D hT hm30 hB h1 h2 ha g1 g2))⟩
  · have ⟨hB,hK,hd,_,_,hdL⟩ := box_bkd (pi := 25) (Bexp := 16) (Kexp := 9) (Dexp := 5) hInBox hIdxLe hReal (by simp) (by native_decide)
    have ⟨c1,c2⟩ := hC0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hdL)))))
    exact ⟨mkHigherDCatalogRow (fun _ h => h) (by decide) md28_z_catalog_covers_enumD5_ok hK (by decide) (md28_mem_unconditional D hT ha0 hm30 hB hK hd c1 c2 he1_0 hq0_0 (by dsimp at hFHi; omega) (hCaps.2.1 hB he1_0) (fun _ h1 _ h2 ha g1 g2 => unconditional_b16_no_adjacent_deg4_deep D hT hm30 hB h1 h2 ha g1 g2))⟩
  · have ⟨hB,hK,hd,_,_,hdL⟩ := box_bkd (pi := 39) (Bexp := 17) (Kexp := 9) (Dexp := 4) hInBox hIdxLe hReal (by simp) (by native_decide)
    have ⟨c1,c2⟩ := hC0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdL, hGTip⟩)))))
    exact ⟨mkHigherDCatalogRow (fun _ h => h) (by decide) md70_bh_catalog_covers_enumD4_ok hK (by decide) (md70_mem_unconditional D hT ha0 hm30 hB hK hd c1 c2 he1_0 hq0_0 (hCaps.2.2.2.1 hB he1_0))⟩
  · have ⟨hB,hK,hd,_,_,hdL⟩ := box_bkd (pi := 44) (Bexp := 17) (Kexp := 9) (Dexp := 4) hInBox hIdxLe hReal (by simp) (by native_decide)
    have ⟨c1,c2⟩ := hC0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdL, hGTip⟩)))))
    exact ⟨mkHigherDCatalogRow (fun _ h => h) (by decide) md70_z_catalog_covers_enumD4_ok hK (by decide) (md70_mem_unconditional D hT ha0 hm30 hB hK hd c1 c2 he1_0 hq0_0 (hCaps.2.2.2.1 hB he1_0))⟩

end

end DiskCovering.N30.Lower.Residual.PartitionTree.HigherDBridge
