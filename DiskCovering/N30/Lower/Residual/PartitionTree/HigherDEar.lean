module

public import DiskCovering.N30.Lower.Residual.PartitionTree.HigherDBridge
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.HigherDBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! Higher-`d` (`d = 4`) single-ear (`c1 = 1`) catalog alignment closing `md[26]` and `md[71]`.

1. Contracts the unique pure-shell ear vertex `sEar` onto the `K - 1` `deepRingEdges` cycle
   (zero Jordan curve; `ZMod 2` filling handles the ear triangle `fEar` directly because
   `sEar` is disjoint from the deep cycle) and extracts the `d = 4, f ∈ {1, 2}` boundary walk
   into `addOneEarHShell (enumD4ByF f (K - 1) dMin dMax false no477)`.
2. Proves `md26_f1_mem_of_earBounds`, `md26_f2_mem_of_earBounds`,
   `md26_f2_pi58_mem_of_deg56` (fixing the `gCore = 3 ∨ gTip = 3` / `5 ≤ siteDegree ≤ 6`
   omission in `PartitionTree.HigherDCatalog.md26_f2_pi58_mem` via
   `PartitionTree.HigherDBridge.pi58CanonList_covers_enumD4F2_56`), and `md71_f2_mem_of_earBounds`.
3. Bridges `ActivePartitionTable.corePeelTable` (`fd[129, 132, 133, 161]`) slice exclusions
   to exact `siteDegree` bounds via `decide +kernel` + `K4AutomatonSpec.classify_outerplanar_deep_core`,
   exporting unified `k3TreeHigherDCatalog_all5` (and `k3TreeHigherDCatalog_all5_of_corePeel`)
   covering all `5/5` higher-`d` cells (`md[25, 26, 28, 70, 71]`, all `11/11` sub-boxes). -/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar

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
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
  (SimpleCycle exists_simpleCycle finRotate_val outgoing incoming)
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
open DiskCovering.N30.Lower.Residual.PartitionTree.HigherDBridge
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative (decodePartitionTreeBundleFromPayload)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount adjacent_of_face interior_degree_ge_four interior_edge_second_face_of_mem)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites BoundarySites incidentFaces siteDegree deepDegree
   shellNeighborDegree deepShellSites pureShellSites singlePocketCount doublePocketCount
   singleEarCount quadCapCount attachedLeafCount oooBoundaryEdges
   disjoint_shell_deep disjoint_boundary_shell disjoint_boundary_deep
   ShellSites_subset_interior DeepSites_subset_interior ShellSites_card DeepSites_card
   deep_site_degree_split)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (dddFaces ddsFaces dssFaces mem_dddFaces_iff)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (deepDssCount deepDdsCount deepDddCount deepBranchCount deep_dss_run_n2_n3_on_cover
   deep_edge_face_double_count dddFaces_card_eq_dddFaceCount)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (deep_euler_of_connected deepRingEdges deepRingEdges_mem_iff
   DeepRingStarData deepRingEdges_star_data deepRingEdges_balanced_nonempty
   deepRingEdges_cycle_covers_all)
open DiskCovering.N30.Lower.Residual.OneDeep.PocketDecomposition
  (exists_filling_of_simple_cycle interior_cycle_filling_no_untouched_shell)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (interiorNeighborCount)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (extractCentralPatchData shellRing centralFaces centralFaces_card_eq
   ssoFaces clean_face_partition)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (deep_star_deg_cap_unconditional_of_cover pureShell_pocket_conservation_of_cover)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction (domainPoint_mem_props)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (attachedLeafCount_zero_of_domainBox oooBoundaryEdges_empty_of_counts_zero)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (opCoreCatalog canonAutVec K4OuterplanarCoreMatch coreTupleOfMatch
   classify_outerplanar_deep_core coreTupleOfEuler)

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

/-! ### Section 1: Arithmetic, Ring Data, and Single-Ear (`c1 = 1`) Contraction -/

private lemma getD0 {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 = xs[i]'hi := by
  simp [List.getD, hi]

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
  have h1 : (pm + x) % K = (pm + y) % K := by
    change (p % K + x) % K = (p % K + y) % K; rw [mod_add_mod, mod_add_mod]; exact h
  have h2 (z) (hz : z < K) : (pm + z) % K = if pm + z < K then pm + z else pm + z - K := by
    by_cases c : pm + z < K
    · rw [ite_eq_left c, mod_eq_of_lt c]
    · rw [ite_eq_right c]
      exact (congrArg (· % K) (show pm + z = (pm + z - K) + K by omega)).trans (by rw [add_mod_right, mod_eq_of_lt (by omega)])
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

private lemma getElem_set!_eq (arr : Array Nat) (idx val t : Nat) (ht : t < arr.size) :
    (arr.set! idx val)[t]'(by simpa using ht) = if t = idx then val else arr[t]'ht := by
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds]
  by_cases hc : idx < arr.size
  · simp only [hc, ↓reduceDIte, Array.getElem_set]; by_cases h : t = idx <;> simp [h, Ne.symm]
  · simp only [hc, ↓reduceDIte]; rw [ite_eq_right (by omega)]

private lemma list_head_getElem {α : Type} (xs : List α) (h : 0 < xs.length) : xs.head? = some (xs[0]'h) := by
  cases xs with | nil => simp at h | cons _ _ => rfl

private lemma list_getLast_getElem {α : Type} (xs : List α) (h : 0 < xs.length) :
    xs.getLast? = some (xs[xs.length - 1]'(by omega)) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]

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
        change key (((List.finRange (len a)).map (mk a))[i]'hi) = (a.val, i)
        rw [getElem_map, List.getElem_finRange, hkey]; rfl
      refine ⟨fun t1 t2 h1 h2 h12 => ?_, fun i hi r => ?_⟩
      · have hCons : (a :: rest).flatMap (fun i => (List.finRange (len i)).map (mk i)) = B ++ R := List.flatMap_cons
        simp only [hCons, List.length_append] at h1 h2 ⊢
        by_cases c1 : t1 < B.length <;> by_cases c2 : t2 < B.length
        · rw [List.getElem_append_left c1, List.getElem_append_left c2, hKB t1 c1, hKB t2 c2]; exact Or.inr ⟨rfl, h12⟩
        · rw [List.getElem_append_left c1, List.getElem_append_right (by omega), hKB t1 c1]
          have hM := getElem_mem (show t2 - B.length < R.length by omega)
          obtain ⟨j, hj, hjM⟩ := mem_flatMap.mp hM; obtain ⟨s, _, hsE⟩ := mem_map.mp hjM
          rw [← hsE, hkey]; exact Or.inl (hH j hj)
        · omega
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          exact iL (t1 - B.length) (t2 - B.length) (by omega) (by omega) (by omega)
      · have hCons : (a :: rest).flatMap (fun i => (List.finRange (len i)).map (mk i)) = B ++ R := List.flatMap_cons
        simp only [hCons, List.length_append]
        rcases mem_cons.mp hi with rfl | hR
        · exact ⟨r.val, by simp only [B, length_map, List.length_finRange]; omega,
            by rw [List.getElem_append_left (by simp [B])]; simp [B]⟩
        · obtain ⟨t, ht, hE⟩ := iC i hR r
          refine ⟨B.length + t, by omega, ?_⟩
          rw [List.getElem_append_right (by omega)]
          exact (show R[B.length + t - B.length]'(by omega) = R[t]'ht by congr 1; omega).trans hE
  have hPw : (List.finRange n).Pairwise (·.val < ·.val) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj h => by simp [List.getElem_finRange, h]
  exact ⟨(hAux _ hPw).1, fun i r => (hAux _ hPw).2 i (List.mem_finRange i) r⟩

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

private abbrev RingData.fin {D : RVC} (dr : RingData D) (o : Nat) : Fin dr.C.length :=
  ⟨(0 + o) % dr.C.length, mod_lt _ dr.C.length_pos⟩
private abbrev RingData.stAt {D : RVC} (dr : RingData D) (o : Nat) := dr.st (dr.fin o)
private lemma RingData.fin_lt {D : RVC} (dr : RingData D) {a : Nat} (ha : a < dr.C.length) : dr.fin a = ⟨a, ha⟩ :=
  Fin.ext (by simp [mod_eq_of_lt ha])
private lemma RingData.fin_eq {D : RVC} (dr : RingData D) {a b : Nat} (h : a % dr.C.length = b % dr.C.length) :
    dr.fin a = dr.fin b := Fin.ext (by simpa [RingData.fin] using h)
private lemma st_val {D : RVC} (dr : RingData D) {i j : Fin dr.C.length} (h : i = j) {α}
    (f : ∀ k, DeepRingStarData D (dr.C.vertex k) → α) : f i (dr.st i) = f j (dr.st j) := by subst h; rfl
private lemma st_iff {D : RVC} (dr : RingData D) {i j : Fin dr.C.length} (h : i = j)
    (P : ∀ k, DeepRingStarData D (dr.C.vertex k) → Prop) : P i (dr.st i) ↔ P j (dr.st j) := by subst h; rfl

private lemma zero_chain_vRL {D : RVC} (dr : RingData D) (a k : Nat)
    (hZ : ∀ j, 0 < j → j < k → (dr.stAt (a + j)).ddsF.length = 0) (hk : 0 < k) :
    (dr.stAt a).vR = (dr.stAt (a + k)).vL := by
  have hRot (x) : finRotate dr.C.length (dr.fin x) = dr.fin (x + 1) :=
    Fin.ext (by rw [finRotate_val]; simp [mod_add_mod])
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

private lemma ring_fout_eq {D : RVC} (C : SimpleCycle (deepRingEdges D))
    (st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i))
    (hNext : ∀ i, C.vertex (finRotate C.length i) = (st i).sNext)
    (hPrev : ∀ i, C.vertex ((finRotate C.length).symm i) = (st i).sPrev) :
    ∀ i, (st i).fOut = (st (finRotate C.length i)).fIn := fun i =>
  directed_edge_unique D.normalizedCover _ _ (C.vertex i, C.vertex (finRotate C.length i))
    (by rw [hNext i]; exact (st i).fOut_dir)
    (by have hP := hPrev (finRotate C.length i); rw [(finRotate C.length).symm_apply_apply] at hP
        rw [hP]; exact (st _).fIn_dir)

private theorem coeff_two_faces {D : RVC} {coeff : D.Face → ZMod 2} {cyc : Edge D.center → ZMod 2}
    (hfill : (∑ f : D.Face, coeff f • faceBoundary f) = cyc) {u v : Fin D.m} (hadj : VoronoiAdjacent D.center u v)
    {f1 f2 : D.Face} (hne : f1 ≠ f2) (h1u : u ∈ f1.val) (h1v : v ∈ f1.val) (h2u : u ∈ f2.val) (h2v : v ∈ f2.val) :
    coeff f1 + coeff f2 = cyc (edgeOfAdjacent hadj) := by
  classical
  let e := edgeOfAdjacent hadj; have hEval := congrFun hfill e; rw [Finset.sum_apply] at hEval
  have hFilt : Finset.univ.filter (fun f => touch f e) = {f1, f2} :=
    (eq_of_subset_of_card_le (fun f hf => Finset.mem_filter.mpr ⟨mem_univ _, by
      simp only [mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl <;> simp [touch, e, edgeOfAdjacent, Finset.insert_subset_iff, *]⟩)
      (by rw [card_pair hne]; exact touching_faces_card_le_two D.normalizedCover e)).symm
  have h1 := edgeCoefficient_eq_filter coeff e; unfold edgeCoefficient at h1
  rw [hFilt, Finset.sum_pair hne] at h1
  exact h1.symm.trans (by simpa [Pi.smul_apply, smul_eq_mul] using hEval)

private theorem centralFaces_card_partition {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (centralFaces D).card =
      (sssFaces D).card + (dssFaces D).card + (ddsFaces D).card + (dddFaces D).card := by
  have hSubC {S : Finset D.Face} (hSsub : ∀ f ∈ S, f.val ⊆ D.interiorSites) : S ⊆ centralFaces D :=
    fun f hf => Finset.mem_filter.mpr ⟨mem_univ _, hSsub f hf⟩
  have hDssSub : dssFaces D ⊆ centralFaces D := hSubC fun f hf => by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by rw [(Finset.mem_filter.mp hf).2]; decide)
    intro v hv; by_cases hzv : z = v
    · exact DeepSites_subset_interior D (hzv ▸ (mem_inter.mp hz).2)
    · have hU := (deep_site_degree_split D (mem_inter.mp hz).2).1 (mem_neighbors.mpr (adjacent_of_face D f hzv (mem_inter.mp hz).1 hv))
      rwa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shell_union_deep_eq_interior D] at hU
  have hDdsSub : ddsFaces D ⊆ centralFaces D := hSubC fun f hf => by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by rw [(Finset.mem_filter.mp hf).2]; decide)
    intro v hv; by_cases hzv : z = v
    · exact DeepSites_subset_interior D (hzv ▸ (mem_inter.mp hz).2)
    · have hU := (deep_site_degree_split D (mem_inter.mp hz).2).1 (mem_neighbors.mpr (adjacent_of_face D f hzv (mem_inter.mp hz).1 hv))
      rwa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shell_union_deep_eq_interior D] at hU
  have hDddSub : dddFaces D ⊆ centralFaces D := hSubC fun f hf =>
    ((mem_dddFaces_iff D f).mp hf).trans (DeepSites_subset_interior D)
  have hEq : centralFaces D = (sssFaces D ∪ dssFaces D) ∪ (ddsFaces D ∪ dddFaces D) := by
    ext f; simp only [Finset.mem_union]
    constructor
    · intro hf
      have hle : (f.val ∩ DeepSites D).card ≤ 3 := (card_le_card inter_subset_left).trans f.card.le
      interval_cases hC : (f.val ∩ DeepSites D).card
      · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hf, hC⟩))
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨mem_univ _, hC⟩))
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨mem_univ _, hC⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨mem_univ _, hC⟩))
    · rintro ((hf | hf) | (hf | hf))
      · exact (Finset.mem_filter.mp hf).1
      · exact hDssSub hf
      · exact hDdsSub hf
      · exact hDddSub hf
  have hDisj (a b : ℕ) (hab : a ≠ b) (S1 S2 : Finset D.Face)
      (h1 : ∀ f ∈ S1, (f.val ∩ DeepSites D).card = a)
      (h2 : ∀ f ∈ S2, (f.val ∩ DeepSites D).card = b) : Disjoint S1 S2 :=
    disjoint_left.mpr fun f hf1 hf2 => hab ((h1 f hf1).symm.trans (h2 f hf2))
  rw [hEq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · ring
  · exact hDisj 2 3 (by decide) _ _ (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
  · exact hDisj 0 1 (by decide) _ _ (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
  · exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨hDisj 0 2 (by decide) _ _ (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2),
         hDisj 0 3 (by decide) _ _ (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)⟩,
       Finset.disjoint_union_right.mpr
        ⟨hDisj 1 2 (by decide) _ _ (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2),
         hDisj 1 3 (by decide) _ _ (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)⟩⟩

private theorem deepRing_base_props (D : RVC) (hT : ResidualTarget D) (hm30 : D.m = 30) :
    ∃ (C : SimpleCycle (deepRingEdges D)) (_ : ∀ i : Fin C.length, C.vertex i ∈ deepShellSites D)
      (st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)),
      Finset.univ.image C.vertex = deepShellSites D ∧
      C.length = (deepShellSites D).card ∧ 4 ≤ C.length ∧
      (∀ i : Fin C.length, C.vertex (finRotate C.length i) = (st i).sNext) ∧
      (∀ i : Fin C.length, C.vertex ((finRotate C.length).symm i) = (st i).sPrev) ∧
      (∀ i : Fin C.length, (st i).vR = (st (finRotate C.length i)).vL) ∧
      Function.Injective (fun i : Fin C.length => (st i).fOut) ∧
      (∀ f ∈ ddsFaces D, ∃! i : Fin C.length, f ∈ (st i).ddsF) ∧
      (∑ i : Fin C.length, (st i).ddsF.length) = (ddsFaces D).card ∧
      (ddsFaces D).card + (dddFaces D).card + 2 = 2 * deepCount D := by
  classical
  have hConn := deepGraphConnected_of_m30 D hT hm30
  have hBN := deepRingEdges_balanced_nonempty D hT hConn
  let C : SimpleCycle (deepRingEdges D) := Classical.choice (exists_simpleCycle hBN.1 hBN.2)
  have hCov := deepRingEdges_cycle_covers_all D hConn C
  have hCLen : C.length = (deepShellSites D).card := by
    have := congrArg Finset.card hCov.1
    rw [Finset.card_image_of_injective _ C.vertex_injective, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hDS (i : Fin C.length) : C.vertex i ∈ deepShellSites D := by
    rw [← hCov.1]; exact Finset.mem_image_of_mem _ (mem_univ i)
  have hS (i : Fin C.length) : C.vertex i ∈ ShellSites D := (Finset.mem_filter.mp (hDS i)).1
  let st (i : Fin C.length) : DeepRingStarData D (C.vertex i) :=
    deepRingEdges_star_data D hConn (C.vertex i) (hDS i)
  have hNext (i : Fin C.length) : C.vertex (finRotate C.length i) = (st i).sNext := by
    have hm : (C.vertex i, C.vertex (finRotate C.length i)) ∈ outgoing (deepRingEdges D) (C.vertex i) :=
      Finset.mem_filter.mpr ⟨C.edge_mem i, rfl⟩
    rw [(st i).out_eq, Finset.mem_singleton] at hm; exact congrArg Prod.snd hm
  have hPrev (i : Fin C.length) : C.vertex ((finRotate C.length).symm i) = (st i).sPrev := by
    have hE : (C.vertex ((finRotate C.length).symm i), C.vertex i) ∈ deepRingEdges D := by
      have h := C.edge_mem ((finRotate C.length).symm i); rwa [(finRotate C.length).apply_symm_apply i] at h
    have hm : (C.vertex ((finRotate C.length).symm i), C.vertex i) ∈ incoming (deepRingEdges D) (C.vertex i) :=
      Finset.mem_filter.mpr ⟨hE, rfl⟩
    rw [(st i).in_eq, Finset.mem_singleton] at hm; exact congrArg Prod.fst hm
  have hFOutEq := ring_fout_eq C st hNext hPrev
  have hVRL (i : Fin C.length) : (st i).vR = (st (finRotate C.length i)).vL := by
    have hSet : ({(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} : Finset (Fin D.m)) =
        {(st (finRotate C.length i)).vL, C.vertex i, C.vertex (finRotate C.length i)} := by
      have h1 := (st i).fOut_val; rw [← hNext i] at h1
      have h2 := (st (finRotate C.length i)).fIn_val
      have hP := hPrev (finRotate C.length i); rw [(finRotate C.length).symm_apply_apply i] at hP
      rw [← hP] at h2; rw [← h1, ← h2, hFOutEq i]
    have hRmem : (st i).vR ∈ ({(st (finRotate C.length i)).vL, C.vertex i,
        C.vertex (finRotate C.length i)} : Finset (Fin D.m)) := by rw [← hSet]; simp
    simp only [mem_insert, Finset.mem_singleton] at hRmem
    rcases hRmem with hEq | h1 | h2
    · exact hEq
    · exact (disjoint_left.mp (disjoint_shell_deep D) (h1.symm ▸ hS i) (st i).vR_mem).elim
    · exact (disjoint_left.mp (disjoint_shell_deep D) (h2.symm ▸ hS (finRotate C.length i)) (st i).vR_mem).elim
  have hFOutInj : Function.Injective (fun i : Fin C.length => (st i).fOut) := by
    intro i j hij; dsimp only at hij
    have hVal : ({(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} : Finset (Fin D.m)) =
        {(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} := by
      have h1 := (st i).fOut_val; rw [← hNext i] at h1
      have h2 := (st j).fOut_val; rw [← hNext j] at h2; rw [← h1, ← h2, hij]
    have hiM : C.vertex i ∈ ({(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} : Finset (Fin D.m)) := by
      rw [← hVal]; simp
    simp only [mem_insert, Finset.mem_singleton] at hiM
    rcases hiM with hD | hEq | hSwap
    · exact (disjoint_left.mp (disjoint_shell_deep D) (hS i) (hD.symm ▸ (st j).vR_mem)).elim
    · exact C.vertex_injective hEq
    · have hiN : C.vertex (finRotate C.length i) ∈
          ({(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} : Finset (Fin D.m)) := by rw [← hVal]; simp
      simp only [mem_insert, Finset.mem_singleton] at hiN
      rcases hiN with hD | hRev | hEqN
      · exact (disjoint_left.mp (disjoint_shell_deep D) (hS _) (hD.symm ▸ (st j).vR_mem)).elim
      · have hDirI : (C.vertex i, C.vertex (finRotate C.length i)) ∈ directedEdges (positiveTriangle (st i).fOut) := by
          rw [hNext i]; exact (st i).fOut_dir
        have hDirJ : (C.vertex j, C.vertex (finRotate C.length j)) ∈ directedEdges (positiveTriangle (st i).fOut) := by
          rw [hij, hNext j]; exact (st j).fOut_dir
        rw [← hSwap, ← hRev] at hDirJ
        exact (positive_no_reverse D.normalizedCover _ hDirI hDirJ).elim
      · have hBad : i = finRotate C.length i := (C.vertex_injective hSwap).trans (C.vertex_injective hEqN).symm
        have hv := congrArg Fin.val hBad; rw [finRotate_val] at hv
        have h1 := i.isLt; have h2 := hCov.2
        by_cases hlt : i.val + 1 < C.length
        · rw [mod_eq_of_lt hlt] at hv; omega
        · rw [show i.val + 1 = C.length by omega, Nat.mod_self] at hv; omega
  have hDdsUniq : ∀ f ∈ ddsFaces D, ∃! i : Fin C.length, f ∈ (st i).ddsF := by
    intro f hf; have hCard := (Finset.mem_filter.mp hf).2
    have hSubS : (f.val \ DeepSites D).card = 1 := by
      have hC := congrArg Finset.card (Finset.sdiff_union_inter f.val (DeepSites D))
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), f.card, hCard] at hC; omega
    obtain ⟨s, hsEq⟩ := Finset.card_eq_one.mp hSubS
    have hsMem : s ∈ f.val \ DeepSites D := by rw [hsEq]; simp
    have hsF := (mem_sdiff.mp hsMem).1; have hsND := (mem_sdiff.mp hsMem).2
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by rw [hCard]; omega)
    have hadj := adjacent_of_face D f (fun h => hsND (by rw [← h]; exact (mem_inter.mp hz).2)) (mem_inter.mp hz).1 hsF
    have hsI := (deep_site_degree_split D (mem_inter.mp hz).2).1 (mem_neighbors.mpr hadj)
    have hsS : s ∈ ShellSites D := (Finset.mem_union.mp hsI).resolve_right hsND
    have hsDS : s ∈ deepShellSites D := Finset.mem_filter.mpr ⟨hsS, z, (mem_inter.mp hz).2, hadj.symm⟩
    rw [← hCov.1] at hsDS; obtain ⟨i, _, rfl⟩ := mem_image.mp hsDS
    refine ⟨i, ((st i).ddsF_iff f).mpr (mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ f, hsF⟩, hf⟩), ?_⟩
    intro j hj; have hInc := mem_inter.mp (((st j).ddsF_iff f).mp hj)
    have hMemS : C.vertex j ∈ f.val \ DeepSites D :=
      mem_sdiff.mpr ⟨(Finset.mem_filter.mp hInc.1).2, disjoint_left.mp (disjoint_shell_deep D) (hS j)⟩
    rw [hsEq, Finset.mem_singleton] at hMemS; exact C.vertex_injective hMemS
  have hSumDds : (∑ i : Fin C.length, (st i).ddsF.length) = (ddsFaces D).card := by
    simp_rw [fun i : Fin C.length => (toFinset_card_of_nodup (st i).ddsF_nodup).symm]
    have hDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin C.length)) : Set (Fin C.length))
        (fun i => (st i).ddsF.toFinset) := fun i _ j _ hij =>
      disjoint_left.mpr fun f hfi hfj => by
        obtain ⟨k, _, hkU⟩ := hDdsUniq f (mem_inter.mp (((st i).ddsF_iff f).mp (mem_toFinset.mp hfi))).2
        exact hij ((hkU i (mem_toFinset.mp hfi)).trans (hkU j (mem_toFinset.mp hfj)).symm)
    have hUn : Finset.univ.biUnion (fun i : Fin C.length => (st i).ddsF.toFinset) = ddsFaces D := by
      ext f; simp only [mem_biUnion, mem_univ, true_and, mem_toFinset]
      exact ⟨fun ⟨i, hf⟩ => (mem_inter.mp (((st i).ddsF_iff f).mp hf)).2,
             fun hf => let ⟨i, hi, _⟩ := hDdsUniq f hf; ⟨i, hi⟩⟩
    rw [← Finset.card_biUnion hDisj, hUn]
  have hEulerD := (deep_edge_face_double_count D).2 (deep_euler_of_connected D hT hConn).1
  exact ⟨C, hDS, st, hCov.1, hCLen, hCov.2, hNext, hPrev, hVRL, hFOutInj, hDdsUniq, hSumDds, hEulerD⟩

private theorem mem_central_or_sso_of_two_shell
    (D : RVC) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0) (hCleanOOO : oooBoundaryEdges D = ∅)
    {f : D.Face} {s w : Fin D.m} (hs : s ∈ ShellSites D) (hw : w ∈ ShellSites D)
    (hne : s ≠ w) (hsf : s ∈ f.val) (hwf : w ∈ f.val) :
    f ∈ centralFaces D ∨
      f ∈ ssoFaces (extractCentralPatchData D hT (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalCoreCover D hT ha0)) := by
  classical
  let P := extractCentralPatchData D hT (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalCoreCover D hT ha0)
  have hPart := clean_face_partition D hT (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalCoreCover D hT ha0) P hCleanOOO
  have hfMem : f ∈ centralFaces D ∪ ssoFaces P ∪ DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.sooFacesClean D := by
    rw [hPart.2.2.2]; exact mem_univ f
  rcases Finset.mem_union.mp hfMem with h12 | h3
  · exact Finset.mem_union.mp h12
  · exfalso; obtain ⟨k, _, rfl⟩ := mem_image.mp h3
    have hApexSh : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D k ∈ ShellSites D := by
      rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_mem_boundary_or_shell D k with hb | hsh
      · exfalso; have hk : k ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨mem_univ k, hb⟩
        rw [hCleanOOO] at hk; exact Finset.notMem_empty k hk
      · exact hsh
    rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_val D k] at hsf hwf
    simp only [mem_insert, Finset.mem_singleton] at hsf hwf
    have hNotB (x : Fin D.m) (hx : x ∈ ShellSites D) (b : Fin D.B) : x ≠ D.boundary.owner b :=
      fun heq => disjoint_left.mp (disjoint_boundary_shell D) (heq ▸ D.boundary.owner_boundary b) hx
    have hsA : s = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D k := by
      rcases hsf with h | h | h; exact (hNotB s hs k h).elim; exact (hNotB s hs _ h).elim; exact h
    have hwA : w = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D k := by
      rcases hwf with h | h | h; exact (hNotB w hw k h).elim; exact (hNotB w hw _ h).elim; exact h
    exact hne (hsA.trans hwA.symm)

private lemma ear1_shift_ne {K tE r : Nat} (hK5 : 5 ≤ K) (htE : tE < K) (hr : r + 1 < K - 1) :
    ((tE + 1) % K + r) % K ≠ (tE + K - 1) % K ∧ ((tE + 1) % K + r) % K ≠ tE := by
  have hL : ((tE + 1) % K + r) % K = (tE + 1 + r) % K := by
    rw [Nat.add_mod ((tE + 1) % K), Nat.mod_mod, ← Nat.add_mod]
  constructor
  · rw [hL]; intro hv
    by_cases c1 : tE = 0
    · subst c1
      rw [Nat.zero_add, mod_eq_of_lt (by omega), Nat.zero_add, mod_eq_of_lt (by omega)] at hv; omega
    · have h2 : (tE + K - 1) % K = tE - 1 := by
        rw [show tE + K - 1 = (tE - 1) + K by omega, add_mod_right, mod_eq_of_lt (by omega)]
      rw [h2] at hv
      by_cases c2 : tE + 1 + r < K
      · rw [mod_eq_of_lt c2] at hv; omega
      · rw [show tE + 1 + r = (tE + 1 + r - K) + K by omega, add_mod_right, mod_eq_of_lt (by omega)] at hv; omega
  · rw [hL]; intro hv
    by_cases c2 : tE + 1 + r < K
    · rw [mod_eq_of_lt c2] at hv; omega
    · rw [show tE + 1 + r = (tE + 1 + r - K) + K by omega, add_mod_right, mod_eq_of_lt (by omega)] at hv; omega

private lemma ear1_insert_length {L : List Nat} {i : Nat} (hi : i < L.length) :
    (insertEarList L i).length = L.length + 1 := by
  unfold insertEarList
  simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton,
    Array.length_toList, Array.size_set!, List.size_toArray]; omega

private lemma ear1_insert_getD {L : List Nat} {i : Nat} (hK2 : 2 ≤ L.length)
    (hi : i < L.length) (k : Nat) (hk : k < L.length + 1) :
    (insertEarList L i).getD k 0 =
      if k < i + 1 then L.getD k 0 + (if k = i then 1 else 0) + (if k = (i + 1) % L.length then 1 else 0)
      else if k = i + 1 then 2
      else L.getD (k - 1) 0 + (if k - 1 = i then 1 else 0) + (if k - 1 = (i + 1) % L.length then 1 else 0) := by
  have hjLt : (i + 1) % L.length < L.length := mod_lt _ (by omega)
  have hji : (i + 1) % L.length ≠ i := by
    by_cases h : i + 1 < L.length
    · rw [mod_eq_of_lt h]; omega
    · rw [show i + 1 = L.length by omega, Nat.mod_self]; omega
  let a := (L.toArray.set! i (L.getD i 0 + 1)).set! ((i + 1) % L.length) (L.getD ((i + 1) % L.length) 0 + 1)
  have haSz : a.size = L.length := by simp [a]
  have haAt (t : Nat) (ht : t < L.length) :
      a.toList.getD t 0 = L.getD t 0 + (if t = i then 1 else 0) + (if t = (i + 1) % L.length then 1 else 0) := by
    have hL : t < a.toList.length := by simpa [haSz] using ht
    rw [List.getD_eq_getElem _ _ hL, Array.getElem_toList]
    dsimp only [a]
    rw [getElem_set!_eq _ _ _ t (by simpa using ht), getElem_set!_eq _ _ _ t (by simpa using ht)]
    by_cases htj : t = (i + 1) % L.length
    · subst htj; simp [hji]
    · by_cases hti : t = i
      · subst hti; simp [Ne.symm hji]
      · simp only [htj, hti, ↓reduceIte, Nat.add_zero]; exact (List.getD_eq_getElem L 0 ht).symm
  unfold insertEarList
  change (a.toList.take (i + 1) ++ [2] ++ a.toList.drop (i + 1)).getD k 0 = _
  have hTk : (a.toList.take (i + 1)).length = i + 1 := by simp [haSz]; omega
  have hTot : (a.toList.take (i + 1) ++ [2] ++ a.toList.drop (i + 1)).length = L.length + 1 := by
    simp [haSz]; omega
  rw [List.getD_eq_getElem _ _ (by rw [hTot]; exact hk)]
  by_cases c1 : k < i + 1
  · rw [ite_eq_left c1, List.getElem_append_left (by simp [hTk]; omega),
        List.getElem_append_left (by rw [hTk]; exact c1), List.getElem_take, ← haAt k (by omega),
        List.getD_eq_getElem _ _ (by simp [haSz]; omega)]
  · rw [ite_eq_right c1]
    by_cases c2 : k = i + 1
    · subst c2; simp [hTk]
    · rw [ite_eq_right c2, List.getElem_append_right (by simp [hTk]; omega), List.getElem_drop]
      have hIdx : i + 1 + (k - (a.toList.take (i + 1) ++ [2]).length) = k - 1 := by simp [hTk]; omega
      simp only [hIdx]; rw [← haAt (k - 1) (by omega), List.getD_eq_getElem _ _ (by simp [haSz]; omega)]

private lemma ear1_canonHShell_eq
    {K tEar p0 iEar : Nat} (hK5 : 5 ≤ K) (htEar : tEar < K) (hiEar : iEar < K - 1)
    (hArr : Array Nat) (hSzH : hArr.size = K) (Lbase : List Nat) (hLbaseLen : Lbase.length = K - 1)
    (ddsLen : Nat → Nat) (hEarVal : hArr.getD tEar 0 = 2)
    (hShiftVal : ∀ m < K - 1,
      hArr.getD (((tEar + 1) % K + m) % K) 0 =
        3 + ddsLen (((iEar + 1) % (K - 1) + m) % (K - 1)) +
          (if ((iEar + 1) % (K - 1) + m) % (K - 1) = iEar ∨
              ((iEar + 1) % (K - 1) + m) % (K - 1) = (iEar + 1) % (K - 1) then 1 else 0))
    (hLbaseVal : ∀ u < K - 1, Lbase.getD u 0 = 3 + ddsLen ((p0 + u) % (K - 1))) :
    canonHShell hArr = canonHShell (insertEarList Lbase ((iEar + (K - 1) - p0 % (K - 1)) % (K - 1))).toArray := by
  have hKPos : 0 < K := by omega
  have hK1Pos : 0 < K - 1 := by omega
  let tNext := (tEar + 1) % K; have htNextLt : tNext < K := mod_lt _ hKPos
  let iPos := (iEar + (K - 1) - p0 % (K - 1)) % (K - 1)
  have hiPosLt : iPos < Lbase.length := by rw [hLbaseLen]; exact mod_lt _ hK1Pos
  have hK2 : 2 ≤ Lbase.length := by rw [hLbaseLen]; omega
  have hInsLen : (insertEarList Lbase iPos).length = K := by rw [ear1_insert_length hiPosLt, hLbaseLen]; omega
  have hPos2 : 0 < (insertEarList Lbase iPos).toArray.size := by simp [hInsLen]; omega
  let sh := ((iPos + 2) % K + K - tNext) % K
  refine canonHShell_eq_of_dihedral (by omega) hPos2 (s := sh) (m := false) ?_
  refine checkHShellDihedralEq_iff.mpr ⟨by rw [hSzH, List.size_toArray, hInsLen], hPos2, fun j hj => ?_⟩
  change j < (insertEarList Lbase iPos).toArray.size at hj
  rw [List.size_toArray, hInsLen] at hj; simp only [Bool.false_eq_true, ↓reduceIte]
  let k := (sh + j) % K; have hkLt : k < K := mod_lt _ hKPos
  have hGetI : (insertEarList Lbase iPos).toArray.getD k 0 = (insertEarList Lbase iPos).getD k 0 := by
    simp [Array.getD, List.getD, hInsLen, hkLt]
  change hArr.getD j 0 = (insertEarList Lbase iPos).toArray.getD ((sh + j) % (insertEarList Lbase iPos).length) 0
  rw [hInsLen, hGetI, ear1_insert_getD hK2 hiPosLt k (by rw [hLbaseLen]; omega)]
  let m := (j + K - tNext) % K
  have hJ_eq_m : (tNext + m) % K = j := cyc_shift htNextLt hj
  have hK_eq_m : k = (iPos + 2 + m) % K := by
    dsimp only [k, sh, m]
    calc (((iPos + 2) % K + K - tNext) % K + j) % K
        = (((iPos + 2) % K + K - tNext) + j) % K := Nat.mod_add_mod _ _ _
      _ = ((iPos + 2) % K + (j + K - tNext)) % K := by congr 1; omega
      _ = ((iPos + 2) % K + (j + K - tNext) % K) % K := (Nat.add_mod_mod _ _ _).symm
      _ = (iPos + 2 + (j + K - tNext) % K) % K := by rw [Nat.mod_add_mod]
  by_cases hmEar : m = K - 1
  · have hjEar : j = tEar := by
      rw [← hJ_eq_m, hmEar]; dsimp only [tNext]
      rw [Nat.mod_add_mod, show tEar + 1 + (K - 1) = tEar + K by omega, add_mod_right, mod_eq_of_lt htEar]
    have hkEar : k = iPos + 1 := by
      rw [hK_eq_m, hmEar, show iPos + 2 + (K - 1) = (iPos + 1) + K by omega,
          add_mod_right, mod_eq_of_lt (by rw [hLbaseLen] at hiPosLt; omega)]
    rw [hjEar, hEarVal, hkEar]; simp
  · have hmLt' : m < K - 1 := by have := mod_lt (j + K - tNext) hKPos; omega
    have hSV := hShiftVal m hmLt'; dsimp only [tNext] at hJ_eq_m; rw [hJ_eq_m] at hSV; rw [hSV]
    let u := if k < iPos + 1 then k else k - 1
    have huLt : u < K - 1 := by dsimp [u]; rw [hLbaseLen] at hiPosLt; split_ifs <;> omega
    have hBaseAt := hLbaseVal u huLt
    have hu_eq : u = (iPos + 1 + m) % (K - 1) := by
      dsimp only [u]; rw [hK_eq_m]; rw [hLbaseLen] at hiPosLt
      by_cases c1 : iPos + 2 + m < K
      · rw [mod_eq_of_lt c1, ite_eq_right (by omega), mod_eq_of_lt (by omega)]; omega
      · rw [show iPos + 2 + m = (iPos + 2 + m - K) + K by omega, add_mod_right, mod_eq_of_lt (by omega),
            ite_eq_left (by omega), show iPos + 1 + m = (iPos + 2 + m - K) + (K - 1) by omega,
            add_mod_right, mod_eq_of_lt (by omega)]
    have hP0iPos : (p0 + iPos) % (K - 1) = iEar := cyc_shift_mod hiEar
    have hIdxU : ((iEar + 1) % (K - 1) + m) % (K - 1) = (p0 + u) % (K - 1) := by
      calc ((iEar + 1) % (K - 1) + m) % (K - 1)
          = ((iEar + 1) + m) % (K - 1) := mod_add_mod _ _ _
        _ = ((p0 + iPos) % (K - 1) + (1 + m)) % (K - 1) := by rw [Nat.add_assoc, hP0iPos]
        _ = (p0 + (iPos + 1 + m)) % (K - 1) := by rw [mod_add_mod]; congr 1; omega
        _ = (p0 + u) % (K - 1) := by rw [hu_eq, add_mod_mod]
    have hiPosK1 : iPos < K - 1 := hLbaseLen ▸ hiPosLt
    have hEq1 : ((p0 + u) % (K - 1) = iEar) ↔ u = iPos :=
      ⟨fun h => mod_add_cancel' huLt hiPosK1 (by rw [h, hP0iPos]), fun h => by rw [h, hP0iPos]⟩
    have hP0iPos1 : (p0 + (iPos + 1) % (K - 1)) % (K - 1) = (iEar + 1) % (K - 1) := by
      rw [add_mod_mod, show p0 + (iPos + 1) = (p0 + iPos) + 1 by omega, ← mod_add_mod (p0 + iPos), hP0iPos]
    have hEq2 : ((p0 + u) % (K - 1) = (iEar + 1) % (K - 1)) ↔ u = (iPos + 1) % (K - 1) :=
      ⟨fun h => mod_add_cancel' huLt (mod_lt _ hK1Pos) (by rw [h, hP0iPos1]), fun h => by rw [h, hP0iPos1]⟩
    have hK_ne_i1 : k ≠ iPos + 1 := by
      rw [hK_eq_m]; intro h; rw [hLbaseLen] at hiPosLt
      by_cases c : iPos + 2 + m < K
      · rw [mod_eq_of_lt c] at h; omega
      · rw [show iPos + 2 + m = (iPos + 2 + m - K) + K by omega, add_mod_right, mod_eq_of_lt (by omega)] at h; omega
    have hI_ne_J : iPos ≠ (iPos + 1) % (K - 1) := by
      by_cases h : iPos + 1 < K - 1
      · rw [mod_eq_of_lt h]; omega
      · rw [show iPos + 1 = K - 1 by omega, Nat.mod_self]; omega
    rw [hIdxU]
    by_cases ck : k < iPos + 1
    · simp only [u, ck, ↓reduceIte] at hEq1 hEq2 hBaseAt ⊢
      simp only [hLbaseLen, hEq1, hEq2, hBaseAt]
      by_cases h1 : k = iPos; · simp [h1, hI_ne_J]
      · by_cases h2 : k = (iPos + 1) % (K - 1) <;> simp [h1, h2, Ne.symm hI_ne_J]
    · simp only [u, ck, hK_ne_i1, ↓reduceIte] at hEq1 hEq2 hBaseAt ⊢
      simp only [hLbaseLen, hEq1, hEq2, hBaseAt]
      by_cases h1 : k - 1 = iPos; · simp [h1, hI_ne_J]
      · by_cases h2 : k - 1 = (iPos + 1) % (K - 1) <;> simp [h1, h2, Ne.symm hI_ne_J]

private lemma addOneEarHShell_mem_of_mem {L : List Nat} {i : Nat} {target : List (List Nat)}
    (hK2 : 2 ≤ L.length) (hi : i < L.length) (hm : canonHShell L.toArray ∈ target) :
    canonHShell (insertEarList L i).toArray ∈ addOneEarHShell target := by
  have hMem1 := canonHShell_insertEarList_mem_addOneEar hK2 hi
  unfold addOneEarHShell at hMem1 ⊢; rw [mem_eraseDups] at hMem1 ⊢
  obtain ⟨x, hx, hIn⟩ := mem_flatMap.mp hMem1; simp only [List.mem_singleton] at hx; subst hx
  exact mem_flatMap.mpr ⟨canonHShell L.toArray, hm, hIn⟩

private lemma ear1_degEar (D : RVC) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hCleanOOO : oooBoundaryEdges D = ∅) (sEar vP vN : Fin D.m) (hEarShell : sEar ∈ ShellSites D)
    (hEarNoDeep : ∀ v ∈ DeepSites D, ¬ VoronoiAdjacent D.center sEar v)
    (fEar : D.Face) (hSssEq : sssFaces D = {fEar}) (hEarVal : fEar.val = {vP, sEar, vN})
    (hVP_ne_ear : vP ≠ sEar) (hVN_ne_ear : vN ≠ sEar) (hVP_ne_VN : vP ≠ vN)
    (hVP_S : vP ∈ ShellSites D) (hVN_S : vN ∈ ShellSites D)
    (P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data D.center D.interiorSites)
    (hP_eq : P = extractCentralPatchData D hT (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalCoreCover D hT ha0))
    {K : Nat} (hSzP : P.size = K) (tEar tPrev tNext : Fin K)
    (htEar : P.vertex (tEar.cast hSzP.symm) = sEar)
    (hvP : P.vertex (tPrev.cast hSzP.symm) = vP) (hvN : P.vertex (tNext.cast hSzP.symm) = vN)
    (hRotP : finRotate P.size (tPrev.cast hSzP.symm) = tEar.cast hSzP.symm)
    (hRotN : finRotate P.size (tEar.cast hSzP.symm) = tNext.cast hSzP.symm) :
    interiorNeighborCount D sEar = 2 := by
  classical
  have hSub : ({vP, vN} : Finset _) ⊆ neighbors D.center sEar ∩ D.interiorSites := fun x hx => by
    simp only [mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl
    · exact mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D fEar hVP_ne_ear.symm
        (by rw [hEarVal]; simp) (by rw [hEarVal]; simp)), ShellSites_subset_interior D hVP_S⟩
    · exact mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D fEar hVN_ne_ear.symm
        (by rw [hEarVal]; simp) (by rw [hEarVal]; simp)), ShellSites_subset_interior D hVN_S⟩
  have hRev : neighbors D.center sEar ∩ D.interiorSites ⊆ {vP, vN} := fun w hw => by
    obtain ⟨hwN, hwI⟩ := mem_inter.mp hw; have hadj := mem_neighbors.mp hwN
    have hwS : w ∈ ShellSites D := by
      rw [← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shell_union_deep_eq_interior D] at hwI
      exact (Finset.mem_union.mp hwI).resolve_right fun hwD => hEarNoDeep w hwD hadj
    let e := edgeOfAdjacent hadj
    obtain ⟨f, hf1, hf2⟩ := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.edge_has_face D.normalizedCover D.rho_half e
    have htc := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch_iff f e).mpr ⟨hf1, hf2⟩
    have hfE : sEar ∈ f.val := htc (by simp [e, edgeOfAdjacent])
    have hfW : w ∈ f.val := htc (by simp [e, edgeOfAdjacent])
    rcases mem_central_or_sso_of_two_shell D hT ha0 hCleanOOO hEarShell hwS hadj.1 hfE hfW with hfC | hfSSO
    · have hD0 : (f.val ∩ DeepSites D).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
        exact hEarNoDeep z (mem_inter.mp hz).2 (adjacent_of_face D f
          (fun h => disjoint_left.mp (disjoint_shell_deep D) (h ▸ hEarShell) (mem_inter.mp hz).2) hfE (mem_inter.mp hz).1)
      have hm : f ∈ sssFaces D := Finset.mem_filter.mpr ⟨hfC, hD0⟩
      rw [hSssEq, Finset.mem_singleton] at hm; rw [hm, hEarVal] at hfW
      simp only [mem_insert, Finset.mem_singleton] at hfW ⊢
      exact hfW.elim Or.inl (fun h => h.elim (fun he => (hadj.1 he.symm).elim) Or.inr)
    · rw [← hP_eq] at hfSSO; obtain ⟨idx, _, rfl⟩ := mem_image.mp hfSSO
      have hOv := P.outside_vertices idx; rw [hOv] at hfE hfW; have hSupB := P.support_outer idx
      simp only [mem_insert, Finset.mem_singleton] at hfE hfW ⊢
      rcases hfE with h1 | h1 | hB
      · rcases hfW with h2 | h2 | hB2
        · exact (hadj.1 (h1.trans h2.symm)).elim
        · have hi := P.vertex.injective (h1.symm.trans htEar.symm); rw [hi, hRotN] at h2; exact Or.inr (h2.trans hvN)
        · exact (disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) hwS).elim
      · rcases hfW with h2 | h2 | hB2
        · have hi : idx = tPrev.cast hSzP.symm := (finRotate P.size).injective
            ((P.vertex.injective (h1.symm.trans htEar.symm)).trans hRotP.symm)
          rw [hi] at h2; exact Or.inl (h2.trans hvP)
        · exact (hadj.1 (h1.trans h2.symm)).elim
        · exact (disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) hwS).elim
      · exact (disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ hSupB) hEarShell).elim
  unfold interiorNeighborCount; rw [eq_of_subset_of_card_le hRev (card_le_card hSub), card_pair hVP_ne_VN]

private lemma ear1_degC (D : RVC) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hKPos : 0 < K) (hCleanOOO : oooBoundaryEdges D = ∅) (sEar : Fin D.m) (hEarShell : sEar ∈ ShellSites D)
    (fEar : D.Face) (hSssEq : sssFaces D = {fEar}) (C : SimpleCycle (deepRingEdges D))
    (st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i))
    (hS : ∀ i : Fin C.length, C.vertex i ∈ ShellSites D)
    (hDS : ∀ i : Fin C.length, C.vertex i ∈ deepShellSites D)
    (hDSSdiff : deepShellSites D = (ShellSites D).erase sEar) (hGe4 : 4 ≤ C.length)
    (hNext : ∀ i : Fin C.length, C.vertex (finRotate C.length i) = (st i).sNext)
    (hPrev : ∀ i : Fin C.length, C.vertex ((finRotate C.length).symm i) = (st i).sPrev)
    (hDssEqImg : Finset.univ.image (fun i : Fin C.length => (st i).fOut) = dssFaces D)
    (iEar : Fin C.length) (hEarVal : fEar.val = {C.vertex iEar, sEar, C.vertex (finRotate C.length iEar)})
    (P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data D.center D.interiorSites)
    (hSzP : P.size = K) (hK : shellCount D = K)
    (hP_eq : P = extractCentralPatchData D hT (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalCoreCover D hT ha0))
    (tEar tPrev : Fin K) (htEar : P.vertex (tEar.cast hSzP.symm) = sEar)
    (hiEar : P.vertex (tPrev.cast hSzP.symm) = C.vertex iEar)
    (hIEarNext : P.vertex (Fin.cast hSzP.symm ⟨(tEar.val + 1) % K, mod_lt _ hKPos⟩) = C.vertex (finRotate C.length iEar))
    (hRotP : finRotate P.size (tPrev.cast hSzP.symm) = tEar.cast hSzP.symm)
    (hRotN : finRotate P.size (tEar.cast hSzP.symm) = Fin.cast hSzP.symm ⟨(tEar.val + 1) % K, mod_lt _ hKPos⟩)
    (hRimMatch : ∀ (t : Fin K), t ≠ tPrev → t ≠ tEar →
      ∃ j : Fin C.length, shellRing P (Fin.cast hK.symm t) = C.vertex j ∧
        shellRing P (Fin.cast hK.symm ⟨(t.val + 1) % K, mod_lt _ hKPos⟩) = C.vertex (finRotate C.length j))
    (i : Fin C.length) :
    interiorNeighborCount D (C.vertex i) = 3 + (st i).ddsF.length +
      (if i = iEar ∨ i = finRotate C.length iEar then 1 else 0) := by
  classical
  have hSplit : interiorNeighborCount D (C.vertex i) = shellNeighborDegree D (C.vertex i) + deepDegree D (C.vertex i) := by
    unfold interiorNeighborCount shellNeighborDegree deepDegree
    have hU : neighbors D.center (C.vertex i) ∩ D.interiorSites =
        (neighbors D.center (C.vertex i) ∩ ShellSites D) ∪ (neighbors D.center (C.vertex i) ∩ DeepSites D) := by
      rw [← Finset.inter_union_distrib_left, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shell_union_deep_eq_interior D]
    rw [hU, Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left inter_subset_right
      (Finset.disjoint_of_subset_right inter_subset_right (disjoint_shell_deep D)))]
  let base : Finset (Fin D.m) := {(st i).sPrev, (st i).sNext}
  let exp : Finset (Fin D.m) := if i = iEar ∨ i = finRotate C.length iEar then insert sEar base else base
  have hPN : (st i).sPrev ≠ (st i).sNext := by
    rw [← hPrev i, ← hNext i]; intro heq
    have hv := congrArg Fin.val (congrArg (finRotate C.length) (C.vertex_injective heq))
    rw [(finRotate C.length).apply_symm_apply, finRotate_val, finRotate_val] at hv
    have := i.isLt
    by_cases c1 : i.val + 1 < C.length
    · rw [mod_eq_of_lt c1] at hv
      by_cases c2 : i.val + 2 < C.length
      · rw [mod_eq_of_lt c2] at hv; omega
      · rw [show i.val + 1 + 1 = C.length by omega, Nat.mod_self] at hv; omega
    · rw [show i.val + 1 = C.length by omega, Nat.mod_self, Nat.zero_add, mod_eq_of_lt (by omega)] at hv; omega
  have hEarNotBase : sEar ∉ base := fun hm => by
    simp only [base, mem_insert, Finset.mem_singleton] at hm; rcases hm with h | h
    · have hS1 := hPrev i ▸ hDS ((finRotate C.length).symm i); rw [hDSSdiff, mem_erase] at hS1; exact hS1.1 h.symm
    · have hS1 := hNext i ▸ hDS (finRotate C.length i); rw [hDSSdiff, mem_erase] at hS1; exact hS1.1 h.symm
  have hSub : exp ⊆ neighbors D.center (C.vertex i) ∩ ShellSites D := fun w hw => by
    by_cases hIs : i = iEar ∨ i = finRotate C.length iEar
    · simp only [exp, hIs, ↓reduceIte, mem_insert] at hw
      rcases hw with rfl | hwB
      · refine mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D fEar
          (fun h => by have hd := hDS i; rw [hDSSdiff, mem_erase] at hd; exact hd.1 h)
          (by rw [hEarVal]; rcases hIs with h1 | h2 <;> [rw [h1]; rw [h2]] <;> simp)
          (by rw [hEarVal]; simp)), hEarShell⟩
      · simp only [base, mem_insert, Finset.mem_singleton] at hwB; rcases hwB with rfl | rfl
        · obtain ⟨_, _, h1, h2, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fIn_dir
          rw [← hPrev i] at h1 hne ⊢; exact mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D _ hne.symm h2 h1), hS _⟩
        · obtain ⟨_, _, h1, h2, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fOut_dir
          rw [← hNext i] at h2 hne ⊢; exact mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D _ hne h1 h2), hS _⟩
    · simp only [exp, hIs, ↓reduceIte, base, mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl
      · obtain ⟨_, _, h1, h2, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fIn_dir
        rw [← hPrev i] at h1 hne ⊢; exact mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D _ hne.symm h2 h1), hS _⟩
      · obtain ⟨_, _, h1, h2, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fOut_dir
        rw [← hNext i] at h2 hne ⊢; exact mem_inter.mpr ⟨mem_neighbors.mpr (adjacent_of_face D _ hne h1 h2), hS _⟩
  have hRev : neighbors D.center (C.vertex i) ∩ ShellSites D ⊆ exp := fun w hw => by
    obtain ⟨hwN, hwS⟩ := mem_inter.mp hw; have hadj := mem_neighbors.mp hwN
    by_cases hwEar : w = sEar
    · subst w
      have hIs : i = iEar ∨ i = finRotate C.length iEar := by
        let e := edgeOfAdjacent hadj
        obtain ⟨f, hf1, hf2⟩ := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.edge_has_face D.normalizedCover D.rho_half e
        have htc := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch_iff f e).mpr ⟨hf1, hf2⟩
        have hfI : C.vertex i ∈ f.val := htc (by simp [e, edgeOfAdjacent])
        have hfE : sEar ∈ f.val := htc (by simp [e, edgeOfAdjacent])
        rcases mem_central_or_sso_of_two_shell D hT ha0 hCleanOOO (hS i) hEarShell hadj.1 hfI hfE with hfC | hfSSO
        · have hD0 : (f.val ∩ DeepSites D).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
            have hPE := hDSSdiff; have hNo : ∀ v ∈ DeepSites D, ¬ VoronoiAdjacent D.center sEar v := fun v hv ha => by
              have hm : sEar ∈ deepShellSites D := Finset.mem_filter.mpr ⟨hEarShell, v, hv, ha⟩
              rw [hPE, mem_erase] at hm; exact hm.1 rfl
            exact hNo z (mem_inter.mp hz).2 (adjacent_of_face D f
              (fun h => disjoint_left.mp (disjoint_shell_deep D) (h ▸ hEarShell) (mem_inter.mp hz).2) hfE (mem_inter.mp hz).1)
          have hm : f ∈ sssFaces D := Finset.mem_filter.mpr ⟨hfC, hD0⟩
          rw [hSssEq, Finset.mem_singleton] at hm; rw [hm, hEarVal] at hfI
          simp only [mem_insert, Finset.mem_singleton] at hfI
          exact hfI.elim (fun h => Or.inl (C.vertex_injective h)) fun h =>
            h.elim (fun h' => by have hd := hDS i; rw [hDSSdiff, mem_erase] at hd; exact (hd.1 h').elim)
              (fun h' => Or.inr (C.vertex_injective h'))
        · rw [← hP_eq] at hfSSO; obtain ⟨idx, _, rfl⟩ := mem_image.mp hfSSO
          have hOv := P.outside_vertices idx; rw [hOv] at hfI hfE; have hSupB := P.support_outer idx
          simp only [mem_insert, Finset.mem_singleton] at hfI hfE
          rcases hfE with h1 | h1 | hB
          · rcases hfI with h2 | h2 | hB2
            · exact (hadj.1 (h2.trans h1.symm)).elim
            · have hi := P.vertex.injective (h1.symm.trans htEar.symm); rw [hi, hRotN] at h2
              exact Or.inr (C.vertex_injective (h2.trans hIEarNext))
            · exact (disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) (hS i)).elim
          · rcases hfI with h2 | h2 | hB2
            · have hi : idx = tPrev.cast hSzP.symm := (finRotate P.size).injective
                ((P.vertex.injective (h1.symm.trans htEar.symm)).trans hRotP.symm)
              rw [hi] at h2; exact Or.inl (C.vertex_injective (h2.trans hiEar))
            · exact (hadj.1 (h2.trans h1.symm)).elim
            · exact (disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) (hS i)).elim
          · exact (disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ hSupB) hEarShell).elim
      simp only [exp, hIs, ↓reduceIte, mem_insert, true_or]
    · have hInBase : w ∈ base := by
        let e := edgeOfAdjacent hadj
        obtain ⟨f, hf1, hf2⟩ := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.edge_has_face D.normalizedCover D.rho_half e
        have htc := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch_iff f e).mpr ⟨hf1, hf2⟩
        have hfI : C.vertex i ∈ f.val := htc (by simp [e, edgeOfAdjacent])
        have hfW : w ∈ f.val := htc (by simp [e, edgeOfAdjacent])
        rcases mem_central_or_sso_of_two_shell D hT ha0 hCleanOOO (hS i) hwS hadj.1 hfI hfW with hfC | hfSSO
        · by_cases hfIsEar : f = fEar
          · subst hfIsEar; rw [hEarVal] at hfI hfW
            simp only [mem_insert, Finset.mem_singleton] at hfI hfW
            have hNotE : C.vertex i ≠ sEar := fun h => by have hd := hDS i; rw [hDSSdiff, mem_erase] at hd; exact hd.1 h
            rcases hfI with h1 | h1 | h1
            · rcases hfW with h2 | h2 | h2
              · exact (hadj.1 (h1.trans h2.symm)).elim
              · exact (hwEar h2).elim
              · have hiE := C.vertex_injective h1
                exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by rw [hiE, ← hNext iEar]; exact h2))
            · exact (hNotE h1).elim
            · rcases hfW with h2 | h2 | h2
              · have hiE := C.vertex_injective h1
                have hP := hPrev (finRotate C.length iEar); rw [(finRotate C.length).symm_apply_apply] at hP
                exact Finset.mem_insert.mpr (Or.inl (by rw [hiE, ← hP]; exact h2))
              · exact (hwEar h2).elim
              · exact (hadj.1 (h1.trans h2.symm)).elim
          · have hDne0 : (f.val ∩ DeepSites D).card ≠ 0 := fun h0 => by
              have hm : f ∈ sssFaces D := Finset.mem_filter.mpr ⟨hfC, h0⟩
              rw [hSssEq, Finset.mem_singleton] at hm; exact hfIsEar hm
            have hfDss : f ∈ dssFaces D := Finset.mem_filter.mpr ⟨mem_univ _, by
              have hPair : ({C.vertex i, w} : Finset _) ⊆ f.val := fun x hx => by
                simp only [mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
              have hSubD : f.val ∩ DeepSites D ⊆ f.val \ {C.vertex i, w} := fun z hz => mem_sdiff.mpr
                ⟨(mem_inter.mp hz).1, fun hm => by
                  simp only [mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl
                  · exact disjoint_left.mp (disjoint_shell_deep D) (hS i) (mem_inter.mp hz).2
                  · exact disjoint_left.mp (disjoint_shell_deep D) hwS (mem_inter.mp hz).2⟩
              have hLe := card_le_card hSubD
              rw [card_sdiff_of_subset hPair, f.card, card_pair hadj.1] at hLe; omega⟩
            rw [← hDssEqImg] at hfDss; obtain ⟨j, _, hjEq⟩ := mem_image.mp hfDss
            rw [← hjEq, (st j).fOut_val] at hfI hfW
            simp only [mem_insert, Finset.mem_singleton] at hfI hfW
            have hI := hfI.resolve_left fun h => disjoint_left.mp (disjoint_shell_deep D) (hS i) (h ▸ (st j).vR_mem)
            have hW := hfW.resolve_left fun h => disjoint_left.mp (disjoint_shell_deep D) hwS (h ▸ (st j).vR_mem)
            rcases hI with h1 | h1 <;> rcases hW with h2 | h2
            · exact (hadj.1 (h1.trans h2.symm)).elim
            · have hj := C.vertex_injective h1; subst hj; exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h2)
            · have hj : j = (finRotate C.length).symm i := (finRotate C.length).injective (by
                rw [(finRotate C.length).apply_symm_apply]; exact C.vertex_injective ((hNext j).trans h1.symm))
              exact Finset.mem_insert.mpr (Or.inl (by rw [← hPrev i, ← hj]; exact h2))
            · exact (hadj.1 (h1.trans h2.symm)).elim
        · rw [← hP_eq] at hfSSO; obtain ⟨idx, _, rfl⟩ := mem_image.mp hfSSO
          have hOv := P.outside_vertices idx; rw [hOv] at hfI hfW
          have hSupB : P.support idx ∈ BoundarySites D := P.support_outer idx
          simp only [mem_insert, Finset.mem_singleton] at hfI hfW
          have hTIdx : (⟨idx.val, hSzP ▸ idx.isLt⟩ : Fin K) ≠ tPrev ∧ (⟨idx.val, hSzP ▸ idx.isLt⟩ : Fin K) ≠ tEar := by
            constructor <;> intro hE
            · have hIdxE : idx = tPrev.cast hSzP.symm := Fin.ext (by simpa using congrArg Fin.val hE)
              rw [hIdxE, hRotP, hiEar, htEar] at hfI hfW
              have hS1 := hS i; have hN1 : C.vertex i ≠ sEar := fun h => by have hd := hDS i; rw [hDSSdiff, mem_erase] at hd; exact hd.1 h
              have hNotBS (x) (hx : x ∈ ShellSites D) (hb : x ∈ BoundarySites D) : False := disjoint_left.mp (disjoint_boundary_shell D) hb hx
              have hP1 : C.vertex i = C.vertex iEar ∨ C.vertex i = sEar ∨ C.vertex i = P.support (tPrev.cast hSzP.symm) := hfI
              have hP2 : w = C.vertex iEar ∨ w = sEar ∨ w = P.support (tPrev.cast hSzP.symm) := hfW
              have hSupB' : P.support (tPrev.cast hSzP.symm) ∈ BoundarySites D := hIdxE ▸ hSupB
              rcases hP1 with h1 | h1 | hB <;> rcases hP2 with h2 | h2 | hB2
              · exact (hadj.1 (h1.trans h2.symm)).elim
              · exact (hwEar h2).elim
              · exact (hNotBS w hwS (hB2 ▸ hSupB')).elim
              · exact (hN1 h1).elim
              · exact (hwEar h2).elim
              · exact (hNotBS w hwS (hB2 ▸ hSupB')).elim
              · exact (hNotBS _ hS1 (hB ▸ hSupB')).elim
              · exact (hNotBS _ hS1 (hB ▸ hSupB')).elim
              · exact (hNotBS _ hS1 (hB ▸ hSupB')).elim
            · have hIdxE : idx = tEar.cast hSzP.symm := Fin.ext (by simpa using congrArg Fin.val hE)
              rw [hIdxE, hRotN, htEar, hIEarNext] at hfI hfW
              have hS1 := hS i; have hN1 : C.vertex i ≠ sEar := fun h => by have hd := hDS i; rw [hDSSdiff, mem_erase] at hd; exact hd.1 h
              have hNotBS (x) (hx : x ∈ ShellSites D) (hb : x ∈ BoundarySites D) : False := disjoint_left.mp (disjoint_boundary_shell D) hb hx
              have hSupB' : P.support (tEar.cast hSzP.symm) ∈ BoundarySites D := hIdxE ▸ hSupB
              rcases hfI with h1 | h1 | hB <;> rcases hfW with h2 | h2 | hB2
              · exact (hN1 h1).elim
              · exact (hN1 h1).elim
              · exact (hNotBS w hwS (hB2 ▸ hSupB')).elim
              · exact (hwEar h2).elim
              · exact (hadj.1 (h1.trans h2.symm)).elim
              · exact (hNotBS w hwS (hB2 ▸ hSupB')).elim
              · exact (hNotBS _ hS1 (hB ▸ hSupB')).elim
              · exact (hNotBS _ hS1 (hB ▸ hSupB')).elim
              · exact (hNotBS _ hS1 (hB ▸ hSupB')).elim
          obtain ⟨j, hj1, hj2⟩ := hRimMatch ⟨idx.val, hSzP ▸ idx.isLt⟩ hTIdx.1 hTIdx.2
          have hj1' : P.vertex idx = C.vertex j := by simpa [shellRing] using hj1
          have hj2' : P.vertex (finRotate P.size idx) = C.vertex (finRotate C.length j) := by
            have hS' : shellRing P (Fin.cast hK.symm ⟨(idx.val + 1) % K, mod_lt _ hKPos⟩) = P.vertex (finRotate P.size idx) := by
              unfold shellRing; congr 1; apply Fin.ext; rw [finRotate_val]; simp [hSzP]
            exact hS'.symm.trans hj2
          rw [hj1', hj2'] at hfI hfW
          have hNotBS (x) (hx : x ∈ ShellSites D) (hb : x ∈ BoundarySites D) : False := disjoint_left.mp (disjoint_boundary_shell D) hb hx
          rcases hfI with h1 | h1 | hB <;> rcases hfW with h2 | h2 | hB2
          · exact (hadj.1 (h1.trans h2.symm)).elim
          · have hj := C.vertex_injective h1; exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by rw [hj, ← hNext j]; exact h2))
          · exact (hNotBS w hwS (hB2 ▸ hSupB)).elim
          · have hj : j = (finRotate C.length).symm i := (finRotate C.length).injective (by
              rw [(finRotate C.length).apply_symm_apply]; exact C.vertex_injective h1.symm)
            exact Finset.mem_insert.mpr (Or.inl (by rw [← hPrev i, ← hj]; exact h2))
          · exact (hadj.1 (h1.trans h2.symm)).elim
          · exact (hNotBS w hwS (hB2 ▸ hSupB)).elim
          · exact (hNotBS _ (hS i) (hB ▸ hSupB)).elim
          · exact (hNotBS _ (hS i) (hB ▸ hSupB)).elim
          · exact (hNotBS _ (hS i) (hB ▸ hSupB)).elim
      by_cases hIs : i = iEar ∨ i = finRotate C.length iEar
      · simp only [exp, hIs, ↓reduceIte]; exact Finset.mem_insert_of_mem hInBase
      · simp only [exp, hIs, ↓reduceIte]; exact hInBase
  rw [hSplit]; change (neighbors D.center (C.vertex i) ∩ ShellSites D).card + _ = _
  rw [eq_of_subset_of_card_le hRev (card_le_card hSub)]
  have hCardExp : exp.card = 2 + (if i = iEar ∨ i = finRotate C.length iEar then 1 else 0) := by
    by_cases hIs : i = iEar ∨ i = finRotate C.length iEar
    · simp only [exp, hIs, ↓reduceIte, card_insert_of_notMem hEarNotBase, base, card_pair hPN]
    · simp only [exp, hIs, ↓reduceIte, base, card_pair hPN]
  have hDLen := (st i).ddsLen_eq; omega

/-- Ear-1 ring package: contracts the unique pure-shell ear vertex `sEar` onto the `K - 1`
`deepRingEdges` cycle, giving exact `hOtherEar` (for `ZMod 2` non-crossing), `hDegEar`, `hDegC`,
and `hEqEar` (matching `canonicalDihedralHShell` to `insertEarList Lbase iPos`). -/
private structure Ear1RingData (D : RVC) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) where
  dr : RingData D
  hCLen : dr.C.length = K - 1
  hK5 : 5 ≤ K
  sEar : Fin D.m
  hEarShell : sEar ∈ ShellSites D
  hNotEar : ∀ i : Fin dr.C.length, dr.C.vertex i ≠ sEar
  fEar : D.Face
  iEar : Fin dr.C.length
  tEar : Fin K
  hOtherEar : ∀ i : Fin dr.C.length,
    (∃ f2 : D.Face, f2 ≠ (dr.st i).fOut ∧ dr.C.vertex i ∈ f2.val ∧
      dr.C.vertex (finRotate dr.C.length i) ∈ f2.val ∧ ∃ o ∈ BoundarySites D, o ∈ f2.val) ∨
    (i = iEar ∧ fEar ≠ (dr.st i).fOut ∧
      dr.C.vertex i ∈ fEar.val ∧ sEar ∈ fEar.val ∧ dr.C.vertex (finRotate dr.C.length i) ∈ fEar.val ∧
      ∃ fP : D.Face, fP ≠ fEar ∧ dr.C.vertex i ∈ fP.val ∧ sEar ∈ fP.val ∧ ∃ o ∈ BoundarySites D, o ∈ fP.val)
  hLiftHShell : ∀ (p0 : Nat) (Lbase : List Nat),
    Lbase.length = K - 1 →
    (∀ u < K - 1, 3 + (dr.stAt (p0 + u)).ddsF.length = Lbase.getD u 0) →
    ∀ {target : List (List Nat)}, canonHShell Lbase.toArray ∈ target →
      canonHShell (cHS D hT ha0 hK 0 false) ∈ addOneEarHShell target

private lemma ear1_ring_of_skel (D : RVC) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0) {K : Nat} (hK : shellCount D = K) :
    Nonempty (Ear1RingData D hT ha0 hK) := by
  classical
  have hPure1 : (pureShellSites D).card = 1 := by
    have := pureShell_pocket_conservation_of_cover D hT hm30; omega
  obtain ⟨sEar, hPureEq⟩ := Finset.card_eq_one.mp hPure1
  have hCleanOOO : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  obtain ⟨C, hDS, st, hImgDS, hCLenDS, hGe4, hNext, hPrev, hVRL, hFOutInj, hDdsUniq, hSumDds, hEulerD⟩ :=
    deepRing_base_props D hT hm30
  have hEarMem : sEar ∈ pureShellSites D := by rw [hPureEq]; simp
  have hEarShell : sEar ∈ ShellSites D := (Finset.mem_filter.mp hEarMem).1
  have hEarNoDeep : ∀ v ∈ DeepSites D, ¬ VoronoiAdjacent D.center sEar v := (Finset.mem_filter.mp hEarMem).2
  have hDSSdiff : deepShellSites D = (ShellSites D).erase sEar := by
    ext s; simp only [mem_erase]; constructor
    · intro hs; refine ⟨fun h => ?_, (Finset.mem_filter.mp hs).1⟩
      subst h; obtain ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp hs; exact hEarNoDeep z hz ha
    · rintro ⟨hne, hsS⟩; by_contra hN
      have hP : s ∈ pureShellSites D := Finset.mem_filter.mpr ⟨hsS, fun v hv ha => hN (Finset.mem_filter.mpr ⟨hsS, v, hv, ha⟩)⟩
      rw [hPureEq, Finset.mem_singleton] at hP; exact hne hP
  have hS (i : Fin C.length) : C.vertex i ∈ ShellSites D := (Finset.mem_filter.mp (hDS i)).1
  have hNotEar (i : Fin C.length) : C.vertex i ≠ sEar := fun h => by
    have hd := hDS i; rw [hDSSdiff, mem_erase] at hd; exact hd.1 h
  have hCLen : C.length = K - 1 := by rw [hCLenDS, hDSSdiff, card_erase_of_mem hEarShell, ShellSites_card, hK]
  have hK5 : 5 ≤ K := by omega
  have hKPos : 0 < K := by omega
  let P := extractCentralPatchData D hT (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalCoreCover D hT ha0)
  have hCentCard := centralFaces_card_eq D hT (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalCoreCover D hT ha0) P
  have hPartC := centralFaces_card_partition D
  have hDssGe : K - 1 ≤ (dssFaces D).card := by
    have hc := card_le_card (show Finset.univ.image (fun i : Fin C.length => (st i).fOut) ⊆ dssFaces D from
      fun _ hf => let ⟨i, _, hi⟩ := mem_image.mp hf; hi ▸ (st i).fOut_dss)
    rwa [Finset.card_image_of_injective _ hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen] at hc
  have hSzP : P.size = K := (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.centralPatch_size_eq_shellCount P).trans hK
  have hEarIdx : ∃ tEar : Fin K, shellRing P (tEar.cast hK.symm) = sEar := by
    have hEarP : sEar ∈ Finset.univ.image P.vertex := by
      rw [P.vertex_image]; exact mem_inter.mpr ⟨ShellSites_subset_interior D hEarShell, hEarShell⟩
    obtain ⟨idx, _, rfl⟩ := mem_image.mp hEarP; exact ⟨idx.cast hSzP, by unfold shellRing; congr 1⟩
  obtain ⟨tEar, htEar⟩ := hEarIdx
  let fEar := P.insideFace (tEar.cast hSzP.symm)
  have hInEarF : fEar ∈ sssFaces D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, P.inside_subset _⟩, ?_⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
    obtain ⟨hzF, hzD⟩ := mem_inter.mp hz
    have hEarF : sEar ∈ fEar.val := by
      obtain ⟨_, _, hv, _, _⟩ := directed_edge_owners D.normalizedCover _ (P.inside_edge (tEar.cast hSzP.symm))
      exact (show P.vertex (tEar.cast hSzP.symm) = sEar from htEar) ▸ hv
    exact hEarNoDeep z hzD (adjacent_of_face D _ (fun h => disjoint_left.mp (disjoint_shell_deep D) (h ▸ hEarShell) hzD) hEarF hzF)
  have hSssEq1 : (sssFaces D).card = 1 := le_antisymm (by omega) (Finset.card_pos.mpr ⟨_, hInEarF⟩)
  have hDssEqImg : Finset.univ.image (fun i : Fin C.length => (st i).fOut) = dssFaces D :=
    eq_of_subset_of_card_le (fun _ hf => let ⟨i, _, hi⟩ := mem_image.mp hf; hi ▸ (st i).fOut_dss)
      (by rw [Finset.card_image_of_injective _ hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen]; omega)
  have hSssEq : sssFaces D = {fEar} :=
    (eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hInEarF) (by rw [hSssEq1, card_singleton])).symm
  let tPrev : Fin K := ⟨(tEar.val + K - 1) % K, mod_lt _ hKPos⟩
  let tNext : Fin K := ⟨(tEar.val + 1) % K, mod_lt _ hKPos⟩
  let vP := shellRing P (tPrev.cast hK.symm); let vN := shellRing P (tNext.cast hK.symm)
  have hRotP : finRotate P.size (tPrev.cast hSzP.symm) = tEar.cast hSzP.symm :=
    Fin.ext (by rw [finRotate_val]; dsimp [tPrev]; rw [hSzP]; exact mod_pred_succ tEar.isLt)
  have hRotN : finRotate P.size (tEar.cast hSzP.symm) = tNext.cast hSzP.symm :=
    Fin.ext (by rw [finRotate_val]; dsimp [tNext]; simp [hSzP])
  have hF2 : P.insideFace (tPrev.cast hSzP.symm) = fEar := by
    obtain ⟨_, _, _, hw, _⟩ := directed_edge_owners D.normalizedCover _ (P.inside_edge (tPrev.cast hSzP.symm))
    rw [hRotP] at hw; have hS2 : sEar ∈ (P.insideFace (tPrev.cast hSzP.symm)).val := htEar ▸ hw
    have hD0 : ((P.insideFace (tPrev.cast hSzP.symm)).val ∩ DeepSites D).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
      exact hEarNoDeep z (mem_inter.mp hz).2 (adjacent_of_face D _
        (fun h => disjoint_left.mp (disjoint_shell_deep D) (h ▸ hEarShell) (mem_inter.mp hz).2) hS2 (mem_inter.mp hz).1)
    have hIn : P.insideFace (tPrev.cast hSzP.symm) ∈ sssFaces D :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, P.inside_subset _⟩, hD0⟩
    rw [hSssEq, Finset.mem_singleton] at hIn; exact hIn
  have hVP_ne_ear : vP ≠ sEar := fun h => by
    have hi := congrArg Fin.val (P.vertex.injective (h.trans htEar.symm)); dsimp [tPrev] at hi; have := tEar.isLt
    by_cases c1 : tEar.val = 0
    · rw [c1, Nat.zero_add, mod_eq_of_lt (by omega)] at hi; omega
    · rw [show tEar.val + K - 1 = (tEar.val - 1) + K by omega, add_mod_right, mod_eq_of_lt (by omega)] at hi; omega
  have hVN_ne_ear : vN ≠ sEar := fun h => by
    have hi := congrArg Fin.val (P.vertex.injective (h.trans htEar.symm)); dsimp [tNext] at hi; have := tEar.isLt
    by_cases c2 : tEar.val + 1 = K; · rw [c2, Nat.mod_self] at hi; omega
    · rw [mod_eq_of_lt (by omega)] at hi; omega
  have hVP_ne_VN : vP ≠ vN := fun heq => by
    have hi := congrArg Fin.val (P.vertex.injective heq); dsimp [tPrev, tNext] at hi; have := tEar.isLt
    by_cases c1 : tEar.val = 0
    · rw [c1, Nat.zero_add, mod_eq_of_lt (by omega), Nat.zero_add, mod_eq_of_lt (by omega)] at hi; omega
    · rw [show tEar.val + K - 1 = (tEar.val - 1) + K by omega, add_mod_right, mod_eq_of_lt (by omega)] at hi
      by_cases c2 : tEar.val + 1 = K; · rw [c2, Nat.mod_self] at hi; omega
      · rw [mod_eq_of_lt (by omega)] at hi; omega
  have hEarVal : fEar.val = {vP, sEar, vN} := by
    obtain ⟨_, _, hvf1, hwf1, _⟩ := directed_edge_owners D.normalizedCover _ (P.inside_edge (tEar.cast hSzP.symm))
    obtain ⟨_, _, hvf2, _, _⟩ := directed_edge_owners D.normalizedCover _ (P.inside_edge (tPrev.cast hSzP.symm))
    rw [hF2] at hvf2; rw [hRotN] at hwf1
    exact (eq_of_subset_of_card_le (fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl; exact hvf2; exact htEar ▸ hvf1; exact hwf1)
      (by rw [fEar.card, card_insert_of_notMem (by simp [hVP_ne_VN, hVP_ne_ear]),
              card_insert_of_notMem (by simp [hVN_ne_ear.symm]), card_singleton])).symm
  have hVP_S : vP ∈ ShellSites D := (mem_inter.mp (P.vertex_mem _)).2
  have hVN_S : vN ∈ ShellSites D := (mem_inter.mp (P.vertex_mem _)).2
  have hVP_DS : vP ∈ deepShellSites D := by rw [hDSSdiff]; exact mem_erase.mpr ⟨hVP_ne_ear, hVP_S⟩
  rw [← hImgDS] at hVP_DS; obtain ⟨iEar, _, hiEar⟩ := mem_image.mp hVP_DS
  have hOppDss : ∃ fOpp ∈ dssFaces D, (vP, vN) ∈ directedEdges (positiveTriangle fOpp) := by
    obtain ⟨fOpp, hfNe, hvPO, hvNO⟩ := interior_edge_second_face_of_mem D
      (ShellSites_subset_interior D hVP_S) fEar (by rw [hEarVal]; simp) (by rw [hEarVal]; simp) hVP_ne_VN
    have hfNotSso : fOpp ∉ ssoFaces P := fun hm => by
      obtain ⟨idx, _, rfl⟩ := mem_image.mp hm
      have hOv := P.outside_vertices idx; rw [hOv] at hvPO hvNO; have hSupB := P.support_outer idx
      simp only [mem_insert, Finset.mem_singleton] at hvPO hvNO
      rcases hvPO with h1 | h1 | hB <;> rcases hvNO with h2 | h2 | hB2
      · exact hVP_ne_VN (h1.trans h2.symm)
      · have hi1 : tPrev.cast hSzP.symm = idx := P.vertex.injective h1
        have hi2 : tNext.cast hSzP.symm = finRotate P.size idx := P.vertex.injective h2
        rw [← hi1, hRotP] at hi2; have hv := congrArg Fin.val hi2; dsimp [tNext] at hv; have := tEar.isLt
        by_cases c2 : tEar.val + 1 = K; · rw [c2, Nat.mod_self] at hv; omega
        · rw [mod_eq_of_lt (by omega)] at hv; omega
      · exact disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) hVN_S
      · have hi1 : tPrev.cast hSzP.symm = finRotate P.size idx := P.vertex.injective h1
        have hi2 : tNext.cast hSzP.symm = idx := P.vertex.injective h2
        rw [← hi2] at hi1; have hv := congrArg Fin.val hi1; rw [finRotate_val] at hv
        dsimp [tPrev, tNext] at hv; rw [hSzP] at hv; have := tEar.isLt
        by_cases c1 : tEar.val = 0
        · rw [c1, Nat.zero_add, mod_eq_of_lt (show K - 1 < K by omega), Nat.zero_add,
              mod_eq_of_lt (show 1 < K by omega), mod_eq_of_lt (show 2 < K by omega)] at hv; omega
        · rw [show tEar.val + K - 1 = (tEar.val - 1) + K by omega, add_mod_right, mod_eq_of_lt (show tEar.val - 1 < K by omega)] at hv
          by_cases c2 : tEar.val + 1 = K
          · rw [c2, Nat.mod_self, Nat.zero_add, mod_eq_of_lt (show 1 < K by omega)] at hv; omega
          · rw [mod_eq_of_lt (show tEar.val + 1 < K by omega)] at hv
            by_cases c3 : tEar.val + 2 = K
            · rw [show tEar.val + 1 + 1 = K by omega, Nat.mod_self] at hv; omega
            · rw [mod_eq_of_lt (show tEar.val + 1 + 1 < K by omega)] at hv; omega
      · exact hVP_ne_VN (h1.trans h2.symm)
      · exact disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) hVN_S
      · exact disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ hSupB) hVP_S
      · exact disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ hSupB) hVP_S
      · exact disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ hSupB) hVP_S
    have hfC : fOpp ∈ centralFaces D :=
      (mem_central_or_sso_of_two_shell D hT ha0 hCleanOOO hVP_S hVN_S hVP_ne_VN hvPO hvNO).resolve_right hfNotSso
    have hfDss : fOpp ∈ dssFaces D := Finset.mem_filter.mpr ⟨mem_univ _, by
      have hNot0 : (fOpp.val ∩ DeepSites D).card ≠ 0 := fun h0 => by
        have hm : fOpp ∈ sssFaces D := Finset.mem_filter.mpr ⟨hfC, h0⟩
        rw [hSssEq, Finset.mem_singleton] at hm; exact hfNe hm
      have hPair : ({vP, vN} : Finset _) ⊆ fOpp.val := fun x hx => by
        simp only [mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hSub : fOpp.val ∩ DeepSites D ⊆ fOpp.val \ {vP, vN} := fun z hz => mem_sdiff.mpr
        ⟨(mem_inter.mp hz).1, fun hm => by
          simp only [mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl
          · exact disjoint_left.mp (disjoint_shell_deep D) hVP_S (mem_inter.mp hz).2
          · exact disjoint_left.mp (disjoint_shell_deep D) hVN_S (mem_inter.mp hz).2⟩
      have hLe := card_le_card hSub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPair, fOpp.card, card_pair hVP_ne_VN] at hLe; omega⟩
    have hEarDir : (vN, vP) ∈ directedEdges (positiveTriangle fEar) := by
      have h1 : (sEar, vN) ∈ directedEdges (positiveTriangle fEar) := by
        have h := P.inside_edge (tEar.cast hSzP.symm); rw [hRotN] at h; exact htEar ▸ h
      have h2 : (vP, sEar) ∈ directedEdges (positiveTriangle fEar) := by
        have h := P.inside_edge (tPrev.cast hSzP.symm); rw [hF2, hRotP] at h; exact htEar ▸ h
      have hTv := positiveTriangle_valid D.normalizedCover fEar
      have hab := hTv.1.1; have hbc := hTv.2.1.1; have hca := hTv.2.2.1
      simp only [directedEdges, mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2 ⊢
      rcases h2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h1 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
      all_goals first
        | exact (hab (b1.symm.trans a2)).elim | exact (hbc (a2.symm.trans b1)).elim
        | exact (hca (a2.symm.trans b1)).elim | exact (hbc (b1.symm.trans a2)).elim
        | exact (hab (a2.symm.trans b1)).elim | exact (hca (b1.symm.trans a2)).elim
        | exact Or.inl ⟨b2, a1⟩ | exact Or.inr (Or.inl ⟨b2, a1⟩) | exact Or.inr (Or.inr ⟨b2, a1⟩)
    have hOppDir := ((directed_or_swap_iff _ (positiveTriangle fOpp) (positiveTriangle_valid D.normalizedCover fOpp) vP vN).mpr
      ⟨hVP_ne_VN, (positiveTriangle_vertices fOpp) ▸ hvPO, (positiveTriangle_vertices fOpp) ▸ hvNO⟩).resolve_right
      fun hRev => hfNe (directed_edge_unique D.normalizedCover _ _ _ hRev hEarDir)
    exact ⟨fOpp, hfDss, hOppDir⟩
  obtain ⟨fOpp, hfOppDss, hfOppDir⟩ := hOppDss
  have hConn := deepGraphConnected_of_m30 D hT hm30
  have hIEarNext : C.vertex (finRotate C.length iEar) = vN := by
    have hE : (C.vertex iEar, vN) ∈ deepRingEdges D := by
      rw [hiEar]; exact (deepRingEdges_mem_iff D hConn _ _).mpr
        ⟨fOpp, hfOppDss, disjoint_left.mp (disjoint_shell_deep D) hVP_S, disjoint_left.mp (disjoint_shell_deep D) hVN_S, hfOppDir⟩
    have hm : (C.vertex iEar, vN) ∈ outgoing (deepRingEdges D) (C.vertex iEar) := Finset.mem_filter.mpr ⟨hE, rfl⟩
    rw [(st iEar).out_eq, Finset.mem_singleton] at hm; rw [hNext iEar]; exact (congrArg Prod.snd hm).symm
  have hRimMatch (t : Fin K) (ht1 : t ≠ tPrev) (ht2 : t ≠ tEar) :
      ∃ i : Fin C.length, shellRing P (t.cast hK.symm) = C.vertex i ∧
        shellRing P (Fin.cast hK.symm ⟨(t.val + 1) % K, mod_lt _ hKPos⟩) = C.vertex (finRotate C.length i) := by
    have hFnotEar : P.insideFace (t.cast hSzP.symm) ≠ fEar := fun hEq => by
      obtain ⟨_, _, hv, hw, hvw, _⟩ := directed_edge_owners D.normalizedCover _ (P.inside_edge (t.cast hSzP.symm))
      rw [hEq, hEarVal] at hv hw
      have hS1 : P.vertex (t.cast hSzP.symm) ≠ sEar := fun h => ht2 (Fin.ext (by simpa using congrArg Fin.val (P.vertex.injective (h.trans htEar.symm))))
      have hS2 : P.vertex (finRotate P.size (t.cast hSzP.symm)) ≠ sEar := fun h => ht1 (Fin.ext (by
        have hi := congrArg Fin.val ((finRotate P.size).injective ((P.vertex.injective (h.trans htEar.symm)).trans hRotP.symm))
        simpa [tPrev, hSzP] using hi))
      simp only [mem_insert, Finset.mem_singleton] at hv hw
      have hv' := hv.elim Or.inl fun h => h.elim (fun he => (hS1 he).elim) Or.inr
      have hw' := hw.elim Or.inl fun h => h.elim (fun he => (hS2 he).elim) Or.inr
      rcases hv' with h1 | h1 <;> rcases hw' with h2 | h2
      · exact hvw (h1.trans h2.symm)
      · exact ht1 (Fin.ext (by simpa using congrArg Fin.val (P.vertex.injective h1)))
      · have hv1 := congrArg Fin.val (P.vertex.injective h1)
        have hv2 := congrArg Fin.val (P.vertex.injective h2)
        rw [finRotate_val] at hv2; simp only [Fin.val_cast, hSzP] at hv1 hv2
        dsimp [tPrev, tNext] at hv1 hv2; have := t.isLt; have := tEar.isLt
        by_cases c0 : tEar.val = 0
        · rw [c0, Nat.zero_add, mod_eq_of_lt (by omega)] at hv1 hv2; rw [hv1, mod_eq_of_lt (by omega)] at hv2; omega
        · rw [show tEar.val + K - 1 = (tEar.val - 1) + K by omega, add_mod_right, mod_eq_of_lt (show tEar.val - 1 < K by omega)] at hv2
          by_cases c1 : tEar.val + 1 = K
          · rw [c1, Nat.mod_self] at hv1; rw [hv1, Nat.zero_add, mod_eq_of_lt (show 1 < K by omega)] at hv2; omega
          · rw [mod_eq_of_lt (show tEar.val + 1 < K by omega)] at hv1; rw [hv1] at hv2
            by_cases c2 : tEar.val + 2 = K
            · rw [show tEar.val + 1 + 1 = K by omega, Nat.mod_self] at hv2; omega
            · rw [mod_eq_of_lt (show tEar.val + 1 + 1 < K by omega)] at hv2; omega
      · exact hvw (h1.trans h2.symm)
    have hDssF : P.insideFace (t.cast hSzP.symm) ∈ dssFaces D := by
      have hfC : P.insideFace (t.cast hSzP.symm) ∈ centralFaces D := Finset.mem_filter.mpr ⟨mem_univ _, P.inside_subset _⟩
      have hNot0 : ((P.insideFace (t.cast hSzP.symm)).val ∩ DeepSites D).card ≠ 0 := fun h0 => by
        have hm : P.insideFace (t.cast hSzP.symm) ∈ sssFaces D := Finset.mem_filter.mpr ⟨hfC, h0⟩
        rw [hSssEq, Finset.mem_singleton] at hm; exact hFnotEar hm
      obtain ⟨_, _, hvf, hwf, hvw, _⟩ := directed_edge_owners D.normalizedCover _ (P.inside_edge (t.cast hSzP.symm))
      have hPair : ({P.vertex (t.cast hSzP.symm), P.vertex (finRotate P.size (t.cast hSzP.symm))} : Finset _) ⊆
          (P.insideFace (t.cast hSzP.symm)).val := fun x hx => by
        simp only [mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl
        · exact hvf
        · exact hwf
      have hSub : (P.insideFace (t.cast hSzP.symm)).val ∩ DeepSites D ⊆
          (P.insideFace (t.cast hSzP.symm)).val \ {P.vertex (t.cast hSzP.symm), P.vertex (finRotate P.size (t.cast hSzP.symm))} :=
        fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).1, fun hm => by
          simp at hm; rcases hm with rfl | rfl
          · exact disjoint_left.mp (disjoint_shell_deep D) (mem_inter.mp (P.vertex_mem _)).2 (mem_inter.mp hz).2
          · exact disjoint_left.mp (disjoint_shell_deep D) (mem_inter.mp (P.vertex_mem _)).2 (mem_inter.mp hz).2⟩
      have hLe := card_le_card hSub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPair, (P.insideFace _).card, card_pair hvw] at hLe
      exact Finset.mem_filter.mpr ⟨mem_univ _, by omega⟩
    rw [← hDssEqImg] at hDssF; obtain ⟨i, _, hiEq⟩ := mem_image.mp hDssF
    have hE := P.inside_edge (t.cast hSzP.symm)
    obtain ⟨_, _, hvf, hwf, hvw, _⟩ := directed_edge_owners D.normalizedCover _ hE
    have hFval : (P.insideFace (t.cast hSzP.symm)).val = {(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} := by
      rw [← hiEq, (st i).fOut_val, ← hNext i]
    have hvEq := (show P.vertex (t.cast hSzP.symm) ∈ ({(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} : Finset _) from hFval ▸ hvf)
    have hwEq := (show P.vertex (finRotate P.size (t.cast hSzP.symm)) ∈ ({(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} : Finset _) from hFval ▸ hwf)
    simp only [mem_insert, Finset.mem_singleton] at hvEq hwEq
    have hv' := hvEq.resolve_left fun h => disjoint_left.mp (disjoint_shell_deep D) (mem_inter.mp (P.vertex_mem _)).2 (h ▸ (st i).vR_mem)
    have hw' := hwEq.resolve_left fun h => disjoint_left.mp (disjoint_shell_deep D) (mem_inter.mp (P.vertex_mem _)).2 (h ▸ (st i).vR_mem)
    have hDirI : (C.vertex i, C.vertex (finRotate C.length i)) ∈ directedEdges (positiveTriangle (P.insideFace (t.cast hSzP.symm))) := by
      rw [← hiEq, hNext i]; exact (st i).fOut_dir
    rcases hv' with hv1 | hv2 <;> rcases hw' with hw1 | hw2
    · exact absurd (hv1.trans hw1.symm) hvw
    · exact ⟨i, hv1, (show shellRing P (Fin.cast hK.symm ⟨(t.val + 1) % K, mod_lt _ hKPos⟩) =
        P.vertex (finRotate P.size (t.cast hSzP.symm)) by unfold shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; simp [hSzP])).trans hw2⟩
    · rw [hv2, hw1] at hE; exact (positive_no_reverse D.normalizedCover _ hDirI hE).elim
    · exact absurd (hv2.trans hw2.symm) hvw
  have hDegEar : interiorNeighborCount D sEar = 2 :=
    ear1_degEar D hT ha0 hCleanOOO sEar vP vN hEarShell hEarNoDeep fEar hSssEq hEarVal
      hVP_ne_ear hVN_ne_ear hVP_ne_VN hVP_S hVN_S P rfl hSzP tEar tPrev tNext htEar rfl rfl hRotP hRotN
  have hDegC (i : Fin C.length) : interiorNeighborCount D (C.vertex i) = 3 + (st i).ddsF.length +
      (if i = iEar ∨ i = finRotate C.length iEar then 1 else 0) :=
    ear1_degC D hT ha0 hKPos hCleanOOO sEar hEarShell fEar hSssEq C st hS hDS hDSSdiff hGe4
      hNext hPrev hDssEqImg iEar (by rw [hEarVal, hiEar, hIEarNext]) P hSzP hK rfl tEar tPrev
      htEar hiEar.symm hIEarNext.symm hRotP hRotN hRimMatch i
  have hShiftAll : ∀ m < K - 1, shellRing P (Fin.cast hK.symm ⟨(tNext.val + m) % K, mod_lt _ hKPos⟩) =
      C.vertex ⟨((finRotate C.length iEar).val + m) % C.length, mod_lt _ C.length_pos⟩ := by
    intro m; induction m with
    | zero =>
      intro _
      have h1 : (⟨(tNext.val + 0) % K, mod_lt _ hKPos⟩ : Fin K) = tNext :=
        Fin.ext (by show (tNext.val + 0) % K = tNext.val; rw [Nat.add_zero, mod_eq_of_lt tNext.isLt])
      have h2 : (⟨((finRotate C.length iEar).val + 0) % C.length, mod_lt _ C.length_pos⟩ : Fin C.length) = finRotate C.length iEar :=
        Fin.ext (by show ((finRotate C.length iEar).val + 0) % C.length = (finRotate C.length iEar).val; rw [Nat.add_zero, mod_eq_of_lt (finRotate C.length iEar).isLt])
      rw [h1, h2]; exact hIEarNext.symm
    | succ r ih =>
      intro hr; let t : Fin K := ⟨(tNext.val + r) % K, mod_lt _ hKPos⟩
      have ⟨hNP, hNE⟩ := ear1_shift_ne hK5 tEar.isLt hr
      obtain ⟨j, hj1, hj2⟩ := hRimMatch t (fun h => hNP (congrArg Fin.val h)) (fun h => hNE (congrArg Fin.val h))
      have hjEq : j = ⟨((finRotate C.length iEar).val + r) % C.length, mod_lt _ C.length_pos⟩ :=
        C.vertex_injective (hj1.symm.trans (ih (by omega)))
      have hNT : Fin.cast hK.symm ⟨(t.val + 1) % K, mod_lt _ hKPos⟩ = Fin.cast hK.symm ⟨(tNext.val + (r + 1)) % K, mod_lt _ hKPos⟩ :=
        Fin.ext (by dsimp [t]; rw [mod_add_mod, Nat.add_assoc])
      have hNJ : finRotate C.length j = ⟨((finRotate C.length iEar).val + (r + 1)) % C.length, mod_lt _ C.length_pos⟩ :=
        Fin.ext (by rw [finRotate_val, hjEq]; dsimp; rw [mod_add_mod, Nat.add_assoc])
      rw [← hNT, hj2, hNJ]
  let dr : RingData D := ⟨C, st, hImgDS, hGe4, hS, hNext, hPrev, ring_fout_eq C st hNext hPrev, hVRL, hDdsUniq, hSumDds, hEulerD⟩
  have hOtherEar : ∀ i : Fin dr.C.length,
      (∃ f2 : D.Face, f2 ≠ (dr.st i).fOut ∧ dr.C.vertex i ∈ f2.val ∧
        dr.C.vertex (finRotate dr.C.length i) ∈ f2.val ∧ ∃ o ∈ BoundarySites D, o ∈ f2.val) ∨
      (i = iEar ∧ fEar ≠ (dr.st i).fOut ∧
        dr.C.vertex i ∈ fEar.val ∧ sEar ∈ fEar.val ∧ dr.C.vertex (finRotate dr.C.length i) ∈ fEar.val ∧
        ∃ fP : D.Face, fP ≠ fEar ∧ dr.C.vertex i ∈ fP.val ∧ sEar ∈ fP.val ∧ ∃ o ∈ BoundarySites D, o ∈ fP.val) := fun i => by
    by_cases hIs : i = iEar
    · right; subst i
      have hFNeOut : fEar ≠ (st iEar).fOut := fun heq => by
        have h1 : (st iEar).vR ∈ fEar.val := by rw [heq, (st iEar).fOut_val]; simp
        rw [hEarVal] at h1; simp only [mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h | h
        · exact disjoint_left.mp (disjoint_shell_deep D) (h ▸ hVP_S) (st iEar).vR_mem
        · exact disjoint_left.mp (disjoint_shell_deep D) (h ▸ hEarShell) (st iEar).vR_mem
        · exact disjoint_left.mp (disjoint_shell_deep D) (h ▸ hVN_S) (st iEar).vR_mem
      have hOv := P.outside_vertices (tPrev.cast hSzP.symm)
      have hB : P.support (tPrev.cast hSzP.symm) ∈ BoundarySites D := P.support_outer (tPrev.cast hSzP.symm)
      have hfPNe : P.outsideFace (tPrev.cast hSzP.symm) ≠ fEar := fun heq => by
        have hIn : P.support (tPrev.cast hSzP.symm) ∈ fEar.val := by rw [← heq, hOv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rw [hEarVal] at hIn; simp only [mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with h | h | h
        · exact disjoint_left.mp (disjoint_boundary_shell D) (h ▸ hB) hVP_S
        · exact disjoint_left.mp (disjoint_boundary_shell D) (h ▸ hB) hEarShell
        · exact disjoint_left.mp (disjoint_boundary_shell D) (h ▸ hB) hVN_S
      exact ⟨rfl, hFNeOut, by change C.vertex iEar ∈ fEar.val; rw [hEarVal, hiEar]; exact Finset.mem_insert_self _ _,
        by rw [hEarVal]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        by change C.vertex (finRotate C.length iEar) ∈ fEar.val; rw [hEarVal, hIEarNext]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        P.outsideFace (tPrev.cast hSzP.symm), hfPNe,
        by change C.vertex iEar ∈ _; rw [hOv, hiEar]; exact Finset.mem_insert_self _ _,
        by rw [hOv, hRotP]; exact (show P.vertex (tEar.cast hSzP.symm) = sEar from htEar) ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        P.support (tPrev.cast hSzP.symm), hB, by rw [hOv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    · left
      let m := (i.val + (K - 1) - (finRotate C.length iEar).val) % (K - 1)
      have hmLt : m < K - 1 := mod_lt _ (by omega)
      let t : Fin K := ⟨(tNext.val + m) % K, mod_lt _ hKPos⟩
      have hShiftM := hShiftAll m hmLt
      have hIdxM : (⟨((finRotate C.length iEar).val + m) % C.length, mod_lt _ C.length_pos⟩ : Fin C.length) = i :=
        Fin.ext (by
          dsimp only
          have hA : (finRotate C.length iEar).val < K - 1 := by rw [← hCLen]; exact (finRotate C.length iEar).isLt
          have hB : i.val < K - 1 := by rw [← hCLen]; exact i.isLt
          have hM : ((finRotate C.length iEar).val + m) % C.length = ((finRotate C.length iEar).val + m) % (K - 1) :=
            congrArg (fun n => ((finRotate C.length iEar).val + m) % n) hCLen
          exact hM.trans (cyc_shift hA hB))
      rw [hIdxM] at hShiftM
      have hNP_t : t ≠ tPrev := fun h => by
        have hV := hShiftM.symm; unfold shellRing at hV
        have hT : t.cast hK.symm = tPrev.cast hK.symm := congrArg (Fin.cast hK.symm) h
        exact hIs (C.vertex_injective (hV.trans (by rw [hT]; exact hiEar.symm)))
      have hNE_t : t ≠ tEar := fun h => by
        have hV := hShiftM.symm; unfold shellRing at hV
        have hT : t.cast hK.symm = tEar.cast hK.symm := congrArg (Fin.cast hK.symm) h
        exact hNotEar i (hV.trans (by rw [hT]; exact htEar))
      obtain ⟨j, hj1, hj2⟩ := hRimMatch t hNP_t hNE_t
      have hjEq : j = i := C.vertex_injective (hj1.symm.trans hShiftM)
      have hV1 : P.vertex (t.cast hSzP.symm) = C.vertex i := by rw [← hjEq]; simpa [shellRing] using hj1
      have hV2 : P.vertex (finRotate P.size (t.cast hSzP.symm)) = C.vertex (finRotate C.length i) := by
        have hS' : shellRing P (Fin.cast hK.symm ⟨(t.val + 1) % K, mod_lt _ hKPos⟩) = P.vertex (finRotate P.size (t.cast hSzP.symm)) := by
          unfold shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; simp [hSzP])
        rw [← hjEq]; exact hS'.symm.trans hj2
      have hOv := P.outside_vertices (t.cast hSzP.symm); have hB : P.support (t.cast hSzP.symm) ∈ BoundarySites D := P.support_outer (t.cast hSzP.symm)
      refine ⟨P.outsideFace (t.cast hSzP.symm), fun heq => by
        have hIn : P.support (t.cast hSzP.symm) ∈ (st i).fOut.val := by rw [← heq, hOv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rw [(st i).fOut_val] at hIn; simp only [mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with hD | h1 | h2
        · exact disjoint_left.mp (disjoint_boundary_deep D) hB (hD ▸ (st i).vR_mem)
        · exact disjoint_left.mp (disjoint_boundary_shell D) (h1 ▸ hB) (hS i)
        · exact disjoint_left.mp (disjoint_boundary_shell D) (h2 ▸ hB) (by rw [← hNext i]; exact hS _),
        by change C.vertex i ∈ _; rw [hOv, hV1]; exact Finset.mem_insert_self _ _,
        by change C.vertex (finRotate C.length i) ∈ _; rw [hOv, hV2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        P.support (t.cast hSzP.symm), hB, by rw [hOv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  refine ⟨⟨dr, hCLen, hK5, sEar, hEarShell, hNotEar, fEar, iEar, tEar, hOtherEar, fun p0 Lbase hLbaseLen hLbaseVal target hm => ?_⟩⟩
  let iPos := (iEar.val + C.length - p0 % C.length) % C.length
  have hiPosLt : iPos < Lbase.length := by rw [hLbaseLen, ← hCLen]; exact mod_lt _ C.length_pos
  have hSzH : (cHS D hT ha0 hK 0 false).size = K := by
    simp [cHS, DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
  have hRingEq (j : Nat) (hj : j < K) : (cHS D hT ha0 hK 0 false).getD j 0 =
      interiorNeighborCount D (shellRing P ((⟨j, hj⟩ : Fin K).cast hK.symm)) := by
    rw [DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralHShell_getD D hT ha0 hK 0 false hj]
    exact congrArg (interiorNeighborCount D) (congrArg (shellRing P) (Fin.ext (by simp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx, mod_eq_of_lt hj])))
  let ddsLen (idx : Nat) : Nat := (st ⟨idx % C.length, mod_lt _ C.length_pos⟩).ddsF.length
  have hEarVal' : (cHS D hT ha0 hK 0 false).getD tEar.val 0 = 2 := by rw [hRingEq tEar.val tEar.isLt]; exact htEar ▸ hDegEar
  have hShiftVal (m : Nat) (hm : m < K - 1) :
      (cHS D hT ha0 hK 0 false).getD (((tEar.val + 1) % K + m) % K) 0 =
        3 + ddsLen (((iEar.val + 1) % (K - 1) + m) % (K - 1)) +
          (if ((iEar.val + 1) % (K - 1) + m) % (K - 1) = iEar.val ∨
              ((iEar.val + 1) % (K - 1) + m) % (K - 1) = (iEar.val + 1) % (K - 1) then 1 else 0) := by
    rw [hRingEq _ (mod_lt _ hKPos), hShiftAll m hm, hDegC]
    have hRV : (finRotate C.length iEar).val = (iEar.val + 1) % (K - 1) := by
      rw [finRotate_val]; exact congrArg ((iEar.val + 1) % ·) hCLen
    have hFinEq : (⟨((finRotate C.length iEar).val + m) % C.length, mod_lt _ C.length_pos⟩ : Fin C.length) =
        ⟨(((iEar.val + 1) % (K - 1) + m) % (K - 1)) % C.length, mod_lt _ C.length_pos⟩ :=
      Fin.ext (by
        dsimp only; rw [hRV]
        exact (congrArg (fun n => ((iEar.val + 1) % (K - 1) + m) % n) hCLen).trans
          (congrArg (fun n => (((iEar.val + 1) % (K - 1) + m) % (K - 1)) % n) hCLen.symm |> fun h =>
            (Nat.mod_mod _ _).symm.trans (by exact congrArg (fun n => (((iEar.val + 1) % (K - 1) + m) % (K - 1)) % n) hCLen.symm)))
    rw [hFinEq]
    have hModLt : ((iEar.val + 1) % (K - 1) + m) % (K - 1) < C.length := Nat.lt_of_lt_of_eq (mod_lt _ (by omega)) hCLen.symm
    have hC1 : ((⟨(((iEar.val + 1) % (K - 1) + m) % (K - 1)) % C.length, mod_lt _ C.length_pos⟩ : Fin C.length) = iEar) ↔
        (((iEar.val + 1) % (K - 1) + m) % (K - 1) = iEar.val) := by rw [Fin.ext_iff]; dsimp; rw [mod_eq_of_lt hModLt]
    have hC2 : ((⟨(((iEar.val + 1) % (K - 1) + m) % (K - 1)) % C.length, mod_lt _ C.length_pos⟩ : Fin C.length) = finRotate C.length iEar) ↔
        (((iEar.val + 1) % (K - 1) + m) % (K - 1) = (iEar.val + 1) % (K - 1)) := by
      rw [Fin.ext_iff, hRV]; dsimp; rw [mod_eq_of_lt hModLt]
    simp only [ddsLen, hC1, hC2]
  have hLbaseVal' (u : Nat) (hu : u < K - 1) : Lbase.getD u 0 = 3 + ddsLen ((p0 + u) % (K - 1)) := by
    rw [← hLbaseVal u hu]; dsimp only [ddsLen]
    exact congrArg (3 + ·) (st_val dr (Fin.ext (by dsimp [dr, RingData.fin]; rw [Nat.zero_add, hCLen, Nat.mod_mod])) (fun _ x => x.ddsF.length))
  have hEqEar := ear1_canonHShell_eq hK5 tEar.isLt (Nat.lt_of_lt_of_eq iEar.isLt hCLen)
    (cHS D hT ha0 hK 0 false) hSzH Lbase hLbaseLen ddsLen hEarVal' hShiftVal hLbaseVal'
  have hiPosEq : (iEar.val + (K - 1) - p0 % (K - 1)) % (K - 1) = iPos :=
    congrArg (fun n => (iEar.val + n - p0 % n) % n) hCLen.symm
  rw [hiPosEq] at hEqEar; rw [hEqEar]
  exact addOneEarHShell_mem_of_mem (by rw [hLbaseLen]; omega) hiPosLt hm

/-! ### Section 2: `ZMod 2` Non-Crossing on `Ear1RingData` & `d = 4` (`f = 1, 2`) Walk Alignment -/

private lemma coeff_eq_across_two_faces' {D : RVC} {coeff : D.Face → ZMod 2} {cyc : Edge D.center → ZMod 2}
    (hfill : (∑ f : D.Face, coeff f • faceBoundary f) = cyc) {u v : Fin D.m} (hadj : VoronoiAdjacent D.center u v)
    {f1 f2 : D.Face} (hne : f1 ≠ f2) (h1u : u ∈ f1.val) (h1v : v ∈ f1.val) (h2u : u ∈ f2.val) (h2v : v ∈ f2.val) :
    coeff f1 + coeff f2 = cyc (edgeOfAdjacent hadj) :=
  coeff_two_faces hfill hadj hne h1u h1v h2u h2v

/-- `ZMod 2` non-crossing for the `dds` walk along an `Ear1RingData` ring: identical to
`PartitionTree.HigherDCatalog.cycle_noncrossing`, discharging `hOutEq` / `hInEq` directly from
`er.hOtherEar` because `sEar` never lies on the deep-cycle loop `vs`. -/
private theorem cycle_noncrossing_ear1 {D : RVC} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {K : Nat} {hK : shellCount D = K} (er : Ear1RingData D hT ha0 hK)
    {i0 : Nat} {steps : List (CycleDDSStep D er.dr.C er.dr.st i0)}
    (hMono : ∀ t1 t2 (h1 : t1 < steps.length) (h2 : t2 < steps.length), t1 < t2 →
      (steps[t1]'h1).off < (steps[t2]'h2).off ∨
      ((steps[t1]'h1).off = (steps[t2]'h2).off ∧ (steps[t1]'h1).r < (steps[t2]'h2).r))
    {t1 t2 t3 t4 : Nat} (h12 : t1 < t2) (h23 : t2 < t3) (h34 : t3 < t4) (h4 : t4 < steps.length)
    (haEq : (steps[t1]'(by omega)).u = (steps[t3]'(by omega)).u)
    (hbEq : (steps[t2]'(by omega)).u = (steps[t4]'(by omega)).u)
    (hab : (steps[t2]'(by omega)).u ≠ (steps[t1]'(by omega)).u) : False := by
  let C := er.dr.C; let st := er.dr.st
  let p1 := steps[t1]'(by omega); let p2 := steps[t2]'(by omega)
  let p3 := steps[t3]'(by omega); let p4 := steps[t4]'(by omega)
  let a := p1.u; let b := p2.u
  let idx (off : Nat) : Fin C.length := ⟨(i0 + off) % C.length, mod_lt _ C.length_pos⟩
  have haD : a ∈ DeepSites D := (st _).ddsV_mem _ (getElem_mem (cycleDDSStep_idx_lt p1).1)
  have hbD : b ∈ DeepSites D := (st _).ddsV_mem _ (getElem_mem (cycleDDSStep_idx_lt p2).1)
  have hMonoLe {x y : Nat} (hxy : x < y) (hy : y < steps.length) :
      (steps[x]'(by omega)).off ≤ (steps[y]'hy).off := by rcases hMono x y (by omega) hy hxy with h | h <;> omega
  have h12le : p1.off ≤ p2.off := hMonoLe h12 (by omega)
  have h23le : p2.off ≤ p3.off := hMonoLe h23 (by omega)
  have h34le : p3.off ≤ p4.off := hMonoLe h34 h4
  have hStepREq (q1 q2 : CycleDDSStep D C st i0) (hO : q1.off = q2.off) (hU : q1.u = q2.u) : q1.r = q2.r := by
    cases q1 with | mk o1 ho1 r1 hr1 => cases q2 with | mk o2 ho2 r2 hr2 =>
    dsimp only at hO; subst hO
    exact (List.Nodup.getElem_inj_iff (ddsV_nodup (er.dr.hS _) (st ⟨(i0 + o1) % C.length, mod_lt _ C.length_pos⟩))).mp hU
  have h13_lt : p1.off < p3.off := by
    by_contra hge
    have hE12 : p1.off = p2.off := by omega
    have hE23 : p2.off = p3.off := by omega
    have hr12 := ((hMono t1 t2 (by omega) (by omega) h12).resolve_left (by change ¬p1.off < p2.off; omega)).2
    have hr23 := ((hMono t2 t3 (by omega) (by omega) h23).resolve_left (by change ¬p2.off < p3.off; omega)).2
    have hEqR := hStepREq p1 p3 (hE12.trans hE23) haEq
    change p1.r < p2.r at hr12; change p2.r < p3.r at hr23; omega
  have h24_lt : p2.off < p4.off := by
    by_contra hge
    have hE23 : p2.off = p3.off := by omega
    have hE34 : p3.off = p4.off := by omega
    have hr23 := ((hMono t2 t3 (by omega) (by omega) h23).resolve_left (by change ¬p2.off < p3.off; omega)).2
    have hr34 := ((hMono t3 t4 (by omega) (by omega) h34).resolve_left (by change ¬p3.off < p4.off; omega)).2
    have hEqR := hStepREq p2 p4 (hE23.trans hE34) hbEq
    change p2.r < p3.r at hr23; change p3.r < p4.r at hr34; omega
  let lenA := p3.off - p1.off + 1
  let vs : List (Fin D.m) := a :: (List.range lenA).map fun k => C.vertex (idx (p1.off + k))
  have hvsLen : 3 ≤ vs.length := by simp [vs, lenA]; omega
  have hidx_inj : ∀ {x y : Nat}, x < C.length → y < C.length → idx x = idx y → x = y := fun hx hy hEq => by
    have hv := congrArg Fin.val hEq; dsimp [idx] at hv
    exact mod_add_cancel' hx hy hv
  have hvsNd : vs.Nodup := List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨_, _, hk⟩ := mem_map.mp hm
      exact disjoint_left.mp (disjoint_shell_deep D) (by rw [← hk]; exact er.dr.hS _) haD,
    (List.nodup_map_iff_inj_on nodup_range).mpr fun k1 hk1 k2 hk2 hEq => by
      have h1 : k1 < lenA := mem_range.mp hk1; have h2 : k2 < lenA := mem_range.mp hk2
      have h3 : p3.off < C.length := p3.hoffLt
      have hInj := hidx_inj (x := p1.off + k1) (y := p1.off + k2) (by dsimp [lenA] at h1; omega) (by dsimp [lenA] at h2; omega) (C.vertex_injective hEq)
      omega⟩
  have hvsAdj : ∀ k (hk : k < vs.length),
      VoronoiAdjacent D.center (vs[k]'hk) (vs[(k + 1) % vs.length]'(mod_lt _ (by omega))) := fun k hk => by
    have hL : vs.length = lenA + 1 := by simp [vs]
    by_cases ck0 : k = 0
    · subst ck0
      have h1 : vs[(0 + 1) % vs.length]'(mod_lt _ (by omega)) = C.vertex (idx p1.off) := by
        simp only [show (0 + 1) % vs.length = 1 from mod_eq_of_lt (by omega), vs,
          List.getElem_cons_succ, getElem_map, getElem_range, Nat.add_zero]
      rw [show vs[0]'hk = a from rfl, h1]
      have hfv := (st (idx p1.off)).ddsF_verts p1.r p1.hrLt
      exact adjacent_of_face D p1.face (fun h => disjoint_left.mp (disjoint_shell_deep D) (h ▸ er.dr.hS _) haD)
        (by change a ∈ ((st (idx p1.off)).ddsF[p1.r]'p1.hrLt).val; rw [hfv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (by change C.vertex (idx p1.off) ∈ ((st (idx p1.off)).ddsF[p1.r]'p1.hrLt).val; rw [hfv]; exact Finset.mem_insert_self _ _)
    · by_cases ckl : k = lenA
      · subst ckl
        have h0 : vs[lenA]'hk = C.vertex (idx p3.off) := Option.some.inj (by
          rw [← List.getElem?_eq_getElem hk]; conv_lhs => rw [show lenA = (lenA - 1) + 1 by omega]
          simp only [vs, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range (by omega : lenA - 1 < lenA), Option.map_some]
          congr 2; dsimp [idx]; congr 1; congr 1; dsimp [lenA]; omega)
        have h1 : vs[(lenA + 1) % vs.length]'(mod_lt _ (by omega)) = a := by
          simp only [show (lenA + 1) % vs.length = 0 by rw [show lenA + 1 = vs.length by omega, Nat.mod_self]]; rfl
        rw [h0, h1]; have hfv := (st (idx p3.off)).ddsF_verts p3.r p3.hrLt
        have ha3 : a = (st (idx p3.off)).ddsV[p3.r]'(cycleDDSStep_idx_lt p3).1 := haEq
        exact adjacent_of_face D p3.face (fun h => disjoint_left.mp (disjoint_shell_deep D) (h ▸ er.dr.hS _) haD)
          (by change C.vertex (idx p3.off) ∈ ((st (idx p3.off)).ddsF[p3.r]'p3.hrLt).val; rw [hfv]; exact Finset.mem_insert_self _ _)
          (by change a ∈ ((st (idx p3.off)).ddsF[p3.r]'p3.hrLt).val; rw [hfv, ha3]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · have h1 : vs[k]'hk = C.vertex (idx (p1.off + (k - 1))) := by cases k with | zero => omega | succ m => simp [vs]
        have h2 : vs[(k + 1) % vs.length]'(mod_lt _ (by omega)) = C.vertex (idx (p1.off + k)) := by
          simp only [show (k + 1) % vs.length = k + 1 from mod_eq_of_lt (by omega), vs,
            List.getElem_cons_succ, getElem_map, getElem_range]
        rw [h1, h2]
        have hRot : finRotate C.length (idx (p1.off + (k - 1))) = idx (p1.off + k) :=
          Fin.ext (by rw [finRotate_val]; dsimp [idx]; rw [mod_add_mod]; congr 1; omega)
        have hDir := (st (idx (p1.off + (k - 1)))).fOut_dir; rw [← er.dr.hNext _, hRot] at hDir
        obtain ⟨_, _, hv1, hv2, hne, _⟩ := directed_edge_owners D.normalizedCover _ hDir
        exact adjacent_of_face D _ hne hv1 hv2
  obtain ⟨coeff, hfill, hcyc1, hcycSub⟩ := exists_filling_of_simple_cycle D vs hvsLen hvsNd hvsAdj
  let edgeSet : Finset (Finset (Fin D.m)) := (Finset.univ : Finset (Fin vs.length)).image fun i =>
    ({vs[i.val]'i.isLt, vs[(i.val + 1) % vs.length]'(mod_lt _ (by omega))} : Finset (Fin D.m))
  let cyc := fun e : Edge D.center => if e.val ∈ edgeSet then (1 : ZMod 2) else 0
  have hvsMem_iff (x : Fin D.m) : x ∈ vs.toFinset ↔ x = a ∨ ∃ q, q < lenA ∧ C.vertex (idx (p1.off + q)) = x := by
    simp only [vs, List.mem_toFinset, mem_cons, mem_map, mem_range]
  have hvsSucc (q) (hq : q < lenA) (hql : q + 1 < vs.length) : vs[q + 1]'hql = C.vertex (idx (p1.off + q)) :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem hql]; simp only [vs, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range hq, Option.map_some])
  have hvsLast (hll : lenA < vs.length) : vs[lenA]'hll = C.vertex (idx p3.off) := Option.some.inj (by
    rw [← List.getElem?_eq_getElem hll]; conv_lhs => rw [show lenA = (lenA - 1) + 1 by omega]
    simp only [vs, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range (by omega : lenA - 1 < lenA), Option.map_some]
    congr 2; dsimp [idx]; congr 1; congr 1; dsimp [lenA]; omega)
  have hvsWrap (k) (hk : k < vs.length) : vs[(k + 1) % vs.length]'(mod_lt _ (by omega)) =
      if k = lenA then a else C.vertex (idx (p1.off + k)) := by
    have hL : vs.length = lenA + 1 := by simp [vs]
    by_cases hkl : k = lenA
    · simp only [hkl, ↓reduceIte, show (lenA + 1) % vs.length = 0 by rw [show lenA + 1 = vs.length by omega, Nat.mod_self]]; rfl
    · simp only [hkl, ↓reduceIte]; exact Option.some.inj (by
        rw [← List.getElem?_eq_getElem (mod_lt _ (by omega)), mod_eq_of_lt (by omega : k + 1 < vs.length)]
        simp only [vs, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range (by omega : k < lenA), Option.map_some])
  have hintCyc : ∀ e, cyc e ≠ 0 → e.val ⊆ D.interiorSites := fun e hne z hz =>
    ((hvsMem_iff z).mp (hcycSub e hne hz)).elim (fun h => h ▸ DeepSites_subset_interior D haD)
      (fun ⟨_, _, h⟩ => h ▸ ShellSites_subset_interior D (er.dr.hS _))
  have hZ := interior_cycle_filling_no_untouched_shell D hfill hintCyc
  have hNoEarCyc : ∀ e, er.sEar ∈ e.val → cyc e = 0 := fun e hm => by
    by_contra hne
    rcases (hvsMem_iff er.sEar).mp (hcycSub e hne hm) with h | ⟨_, _, h⟩
    · exact disjoint_left.mp (disjoint_shell_deep D) er.hEarShell (h ▸ haD)
    · exact er.hNotEar _ h
  have hOutEq (i : Fin C.length) : coeff (st i).fOut = cyc (edgeOfAdjacent (adjacent_of_face D (st i).fOut
      (a := C.vertex i) (b := C.vertex (finRotate C.length i))
      (by obtain ⟨_, _, _, _, h, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fOut_dir; rwa [← er.dr.hNext i] at h)
      (by rw [(st i).fOut_val]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (by rw [(st i).fOut_val, ← er.dr.hNext i]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))) := by
    have hV1 (j : Fin C.length) : C.vertex j ∈ (st j).fOut.val := by rw [(st j).fOut_val]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hV2 (j : Fin C.length) : C.vertex (finRotate C.length j) ∈ (st j).fOut.val := by
      rw [(st j).fOut_val, ← er.dr.hNext j]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases er.hOtherEar i with ⟨f2, hne, h1, h2, o, ho, hof⟩ | ⟨_, hneF, h1F, hEF, h2F, fP, hfPne, h1P, hEP, o, ho, hoP⟩
    · have hE := coeff_eq_across_two_faces' hfill (adjacent_of_face D (st i).fOut
        (a := C.vertex i) (b := C.vertex (finRotate C.length i))
        (by obtain ⟨_, _, _, _, h, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fOut_dir; rwa [← er.dr.hNext i] at h)
        (hV1 i) (hV2 i)) hne.symm (hV1 i) (hV2 i) h1 h2
      rwa [hZ.1 f2 o ho hof, add_zero] at hE
    · have hFE : coeff er.fEar = 0 := by
        have hE1 := coeff_eq_across_two_faces' hfill (adjacent_of_face D er.fEar (er.hNotEar i) h1F hEF)
          hfPne.symm h1F hEF h1P hEP
        rw [hZ.1 fP o ho hoP, add_zero] at hE1
        exact hE1.trans (hNoEarCyc _ (by change er.sEar ∈ ({_, _} : Finset _); simp))
      have hE := coeff_eq_across_two_faces' hfill (adjacent_of_face D (st i).fOut
        (a := C.vertex i) (b := C.vertex (finRotate C.length i))
        (by obtain ⟨_, _, _, _, h, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fOut_dir; rwa [← er.dr.hNext i] at h)
        (hV1 i) (hV2 i)) hneF.symm (hV1 i) (hV2 i) h1F h2F
      rwa [hFE, add_zero] at hE
  have hInEq (i : Fin C.length) : coeff (st i).fIn = cyc (edgeOfAdjacent (adjacent_of_face D (st i).fIn
      (a := C.vertex ((finRotate C.length).symm i)) (b := C.vertex i)
      (by obtain ⟨_, _, _, _, h, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fIn_dir; rwa [← er.dr.hPrev i] at h)
      (by rw [(st i).fIn_val, ← er.dr.hPrev i]; simp [C, st]) (by rw [(st i).fIn_val]; simp [C, st]))) := by
    let j := (finRotate C.length).symm i; have hRot : finRotate C.length j = i := (finRotate C.length).apply_symm_apply i
    exact (congrArg coeff (by have := er.dr.hFOutEq j; rw [hRot] at this; exact this.symm)).trans
      ((hOutEq j).trans (congrArg cyc (Subtype.ext (by dsimp [edgeOfAdjacent]; rw [show (finRotate C.length).symm i = j from rfl, hRot]))))
  have hCycDeep0 (j : Fin C.length) (w : Fin D.m) (hwD : w ∈ DeepSites D) (hadj : VoronoiAdjacent D.center (C.vertex j) w)
      (hNo : w ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) : cyc (edgeOfAdjacent hadj) = 0 := by
    let e := edgeOfAdjacent hadj; change (if e.val ∈ edgeSet then (1 : ZMod 2) else 0) = 0; by_contra hne
    have hMemE : e.val ∈ edgeSet := by by_contra hn; exact hne (ite_eq_right hn)
    obtain ⟨k, _, hk⟩ := mem_image.mp hMemE
    have hSet : ({C.vertex j, w} : Finset (Fin D.m)) = {vs[k.val]'k.isLt, vs[(k.val + 1) % vs.length]'(mod_lt _ (by omega))} := hk.symm
    have hL : vs.length = lenA + 1 := by simp [vs]
    have hNotS (q) : C.vertex (idx q) ≠ w := fun h => disjoint_left.mp (disjoint_shell_deep D) (h ▸ er.dr.hS _) hwD
    have hNotDA : C.vertex j ≠ a := fun h => disjoint_left.mp (disjoint_shell_deep D) (er.dr.hS j) (h ▸ haD)
    have hK_case : k.val = 0 ∨ k.val = lenA := by
      have hwM : w ∈ ({vs[k.val]'k.isLt, vs[(k.val + 1) % vs.length]'(mod_lt _ (by omega))} : Finset _) := by rw [← hSet]; simp
      simp only [mem_insert, Finset.mem_singleton] at hwM
      rcases hwM with h | h
      · by_cases hk0 : k.val = 0; · exact Or.inl hk0
        · have hV := hvsSucc (k.val - 1) (by omega) (by omega)
          exact (hNotS _ ((show vs[k.val]'k.isLt = C.vertex (idx (p1.off + (k.val - 1))) by simpa [show k.val - 1 + 1 = k.val by omega] using hV).symm.trans h.symm)).elim
      · by_cases hkl : k.val = lenA; · exact Or.inr hkl
        · rw [hvsWrap k.val k.isLt, ite_eq_right hkl] at h; exact (hNotS _ h.symm).elim
    rcases hK_case with hk0 | hkl
    · rw [show vs[k.val]'k.isLt = a from Option.some.inj (by rw [← List.getElem?_eq_getElem k.isLt, hk0]; rfl),
          hvsWrap k.val k.isLt, ite_eq_right (by omega), hk0, Nat.add_zero] at hSet
      have hwM : w ∈ ({a, C.vertex (idx p1.off)} : Finset _) := by rw [← hSet]; simp
      have hjM : C.vertex j ∈ ({a, C.vertex (idx p1.off)} : Finset _) := by rw [← hSet]; simp
      simp only [mem_insert, Finset.mem_singleton] at hwM hjM
      exact hNo.elim (fun hn => hn (hwM.resolve_right (hNotS _ ∘ Eq.symm))) (fun ⟨h1, _⟩ => h1 (C.vertex_injective (hjM.resolve_left hNotDA)))
    · rw [show vs[k.val]'k.isLt = C.vertex (idx p3.off) from Option.some.inj (by rw [← List.getElem?_eq_getElem k.isLt, hkl, List.getElem?_eq_getElem (by omega)]; exact congrArg some (hvsLast (by omega))),
          hvsWrap k.val k.isLt, ite_eq_left hkl] at hSet
      have hwM : w ∈ ({C.vertex (idx p3.off), a} : Finset _) := by rw [← hSet]; simp
      have hjM : C.vertex j ∈ ({C.vertex (idx p3.off), a} : Finset _) := by rw [← hSet]; simp
      simp only [mem_insert, Finset.mem_singleton] at hwM hjM
      exact hNo.elim (fun hn => hn (hwM.resolve_left (hNotS _ ∘ Eq.symm))) (fun ⟨_, h3⟩ => h3 (C.vertex_injective (hjM.resolve_right hNotDA)))
  have hDdsStep (j : Fin C.length) (r : Nat) (hr : r + 1 < (st j).ddsF.length)
      (hNo : (st j).ddsV[r + 1]'(by rw [(st j).hLen]; omega) ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      coeff ((st j).ddsF[r]'(by omega)) = coeff ((st j).ddsF[r + 1]'hr) := by
    have hD := (st j).ddsV_mem _ (getElem_mem (show r + 1 < (st j).ddsV.length by rw [(st j).hLen]; omega))
    have hadj := adjacent_of_face D ((st j).ddsF[r + 1]'hr) (a := C.vertex j) (b := (st j).ddsV[r + 1]'(by rw [(st j).hLen]; omega))
      (fun h => disjoint_left.mp (disjoint_shell_deep D) (h ▸ er.dr.hS j) hD)
      (by rw [(st j).ddsF_verts (r + 1) hr]; dsimp only [C, st]; simp) (by rw [(st j).ddsF_verts (r + 1) hr]; dsimp only [C, st]; simp)
    exact CharTwo.add_eq_zero.mp ((coeff_eq_across_two_faces' hfill hadj (fun h => by have := (List.Nodup.getElem_inj_iff (st j).ddsF_nodup).mp h; omega)
      (by rw [(st j).ddsF_verts r (by omega)]; dsimp only [C, st]; simp) (by rw [(st j).ddsF_verts r (by omega)]; dsimp only [C, st]; simp)
      (by rw [(st j).ddsF_verts (r + 1) hr]; dsimp only [C, st]; simp) (by rw [(st j).ddsF_verts (r + 1) hr]; dsimp only [C, st]; simp)).trans (hCycDeep0 j _ hD hadj hNo))
  have hDdsFirst (j : Fin C.length) (hp : 0 < (st j).ddsF.length) (hNo : (st j).vL ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      coeff (st j).fIn = coeff ((st j).ddsF[0]'hp) := by
    have hV0 : (st j).ddsV[0]'(by rw [(st j).hLen]; omega) = (st j).vL := by
      have h := (st j).ddsV_head; rw [list_head_getElem _ (by rw [(st j).hLen]; omega)] at h; exact Option.some.inj h
    have hadj := adjacent_of_face D (st j).fIn (a := C.vertex j) (b := (st j).vL)
      (fun h => disjoint_left.mp (disjoint_shell_deep D) (h ▸ er.dr.hS j) (st j).vL_mem)
      (by rw [(st j).fIn_val]; dsimp only [C, st]; simp) (by rw [(st j).fIn_val]; dsimp only [C, st]; simp)
    have hNe : (st j).fIn ≠ (st j).ddsF[0]'hp := fun h => by
      have h1 := (Finset.mem_filter.mp (mem_inter.mp (((st j).ddsF_iff _).mp (getElem_mem hp))).2).2
      rw [← h] at h1; have h2 := (Finset.mem_filter.mp (st j).fIn_dss).2; omega
    exact CharTwo.add_eq_zero.mp ((coeff_eq_across_two_faces' hfill hadj hNe
      (by rw [(st j).fIn_val]; dsimp only [C, st]; simp) (by rw [(st j).fIn_val]; dsimp only [C, st]; simp)
      (by rw [(st j).ddsF_verts 0 hp]; dsimp only [C, st]; simp) (by rw [(st j).ddsF_verts 0 hp, hV0]; dsimp only [C, st]; simp)).trans (hCycDeep0 j _ (st j).vL_mem hadj hNo))
  have hDdsLast (j : Fin C.length) (hp : 0 < (st j).ddsF.length) (hNo : (st j).vR ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      coeff ((st j).ddsF[(st j).ddsF.length - 1]'(by omega)) = coeff (st j).fOut := by
    have hVL : (st j).ddsV[(st j).ddsF.length - 1 + 1]'(by rw [(st j).hLen]; omega) = (st j).vR := by
      have h := (st j).ddsV_last; rw [list_getLast_getElem _ (by rw [(st j).hLen]; omega)] at h
      exact (by congr 1; rw [(st j).hLen]; omega : _ = (st j).ddsV[(st j).ddsV.length - 1]'(by rw [(st j).hLen]; omega)).trans (Option.some.inj h)
    have hadj := adjacent_of_face D (st j).fOut (a := C.vertex j) (b := (st j).vR)
      (fun h => disjoint_left.mp (disjoint_shell_deep D) (h ▸ er.dr.hS j) (st j).vR_mem)
      (by rw [(st j).fOut_val]; dsimp only [C, st]; simp) (by rw [(st j).fOut_val]; dsimp only [C, st]; simp)
    have hNe : (st j).ddsF[(st j).ddsF.length - 1]'(by omega) ≠ (st j).fOut := fun h => by
      have h1 := (Finset.mem_filter.mp (mem_inter.mp (((st j).ddsF_iff _).mp (getElem_mem (show (st j).ddsF.length - 1 < (st j).ddsF.length by omega)))).2).2
      rw [h] at h1; have h2 := (Finset.mem_filter.mp (st j).fOut_dss).2; omega
    exact CharTwo.add_eq_zero.mp ((coeff_eq_across_two_faces' hfill hadj hNe
      (by rw [(st j).ddsF_verts _ (by omega)]; dsimp only [C, st]; simp) (by rw [(st j).ddsF_verts _ (by omega), hVL]; dsimp only [C, st]; simp)
      (by rw [(st j).fOut_val]; dsimp only [C, st]; simp) (by rw [(st j).fOut_val]; dsimp only [C, st]; simp)).trans (hCycDeep0 j _ (st j).vR_mem hadj hNo))
  have hChainUp (j : Fin C.length) (r) (hr : r < (st j).ddsF.length)
      (hNo : ∀ m (_ : m ≤ r), (st j).ddsV[m]'(by have := (st j).hLen; omega) ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      coeff ((st j).ddsF[r]'hr) = coeff (st j).fIn := by
    induction r with
    | zero =>
      have hV0 : (st j).ddsV[0]'(by rw [(st j).hLen]; omega) = (st j).vL := by
        have h := (st j).ddsV_head; rw [list_head_getElem _ (by rw [(st j).hLen]; omega)] at h; exact Option.some.inj h
      exact (hDdsFirst j hr (hV0 ▸ hNo 0 (Nat.zero_le _))).symm
    | succ m ih => exact (hDdsStep j m hr (hNo (m + 1) le_rfl)).symm.trans (ih (by omega) (fun x hx => hNo x (by omega)))
  have hChainDown (j : Fin C.length) (r) (hr : r < (st j).ddsF.length)
      (hNo : ∀ m, r < m → (hm : m ≤ (st j).ddsF.length) →
        (st j).ddsV[m]'(by have := (st j).hLen; omega) ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      coeff ((st j).ddsF[r]'hr) = coeff (st j).fOut := by
    have hAux : ∀ k (_ : r + k < (st j).ddsF.length), coeff ((st j).ddsF[r]'hr) = coeff ((st j).ddsF[r + k]'(by omega)) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ m ih => intro hm; exact (ih (by omega)).trans (hDdsStep j (r + m) hm (hNo (r + m + 1) (by omega) (by omega)))
    have hVL : (st j).ddsV[(st j).ddsF.length]'(by rw [(st j).hLen]; omega) = (st j).vR := by
      have h := (st j).ddsV_last; rw [list_getLast_getElem _ (by rw [(st j).hLen]; omega)] at h; simpa [(st j).hLen] using Option.some.inj h
    exact (hAux ((st j).ddsF.length - 1 - r) (by omega)).trans
      (by simpa [show r + ((st j).ddsF.length - 1 - r) = (st j).ddsF.length - 1 by omega] using hDdsLast j (by omega) (hVL ▸ hNo (st j).ddsF.length (by omega) le_rfl))
  have hOutVal (off) (_ : off < C.length) (hIn : p1.off ≤ off ∧ off < p3.off) : coeff (st (idx off)).fOut = 1 := by
    rw [hOutEq (idx off)]; let k := off - p1.off
    have h1 := hcyc1 ⟨k + 1, by simp [vs, lenA]; omega⟩
    have hE : edgeOfAdjacent (adjacent_of_face D (st (idx off)).fOut (a := C.vertex (idx off)) (b := C.vertex (finRotate C.length (idx off)))
        (by obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st (idx off)).fOut_dir; rwa [← er.dr.hNext _] at hne)
        (by rw [(st (idx off)).fOut_val]; simp [C, st]) (by rw [(st (idx off)).fOut_val, ← er.dr.hNext _]; simp [C, st])) =
        edgeOfAdjacent (hvsAdj (k + 1) (by simp [vs, lenA]; omega)) := Subtype.ext (by
      dsimp only [edgeOfAdjacent]; rw [hvsSucc k (by omega) (by simp [vs, lenA]; omega), hvsWrap (k + 1) (by simp [vs, lenA]; omega), ite_eq_right (by omega),
        show p1.off + k = off by omega, show finRotate C.length (idx off) = idx (p1.off + (k + 1)) from Fin.ext (by rw [finRotate_val]; dsimp [idx]; rw [mod_add_mod]; congr 1; omega)])
    rwa [hE]
  have hInVal (off) (_ : off < C.length) (hIn : p1.off < off ∧ off ≤ p3.off) : coeff (st (idx off)).fIn = 1 := by
    rw [hInEq (idx off)]; let k := off - p1.off
    have h1 := hcyc1 ⟨k, by simp [vs, lenA]; omega⟩
    have hE : edgeOfAdjacent (adjacent_of_face D (st (idx off)).fIn (a := C.vertex ((finRotate C.length).symm (idx off))) (b := C.vertex (idx off))
        (by obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st (idx off)).fIn_dir; rwa [← er.dr.hPrev _] at hne)
        (by rw [(st (idx off)).fIn_val, ← er.dr.hPrev _]; simp [C, st]) (by rw [(st (idx off)).fIn_val]; simp [C, st])) =
        edgeOfAdjacent (hvsAdj k (by simp [vs, lenA]; omega)) := Subtype.ext (by
      dsimp only [edgeOfAdjacent]
      have hPI : (finRotate C.length).symm (idx off) = idx (off - 1) := (finRotate C.length).injective (by
        rw [(finRotate C.length).apply_symm_apply]; exact Fin.ext (by rw [finRotate_val]; dsimp [idx]; rw [mod_add_mod]; congr 1; omega))
      rw [hPI, show vs[k]'(by simp [vs, lenA]; omega) = C.vertex (idx (off - 1)) by
            simpa [show k - 1 + 1 = k by omega, show p1.off + (k - 1) = off - 1 by omega] using hvsSucc (k - 1) (by omega) (by simp [vs, lenA]; omega),
          hvsWrap k (by simp [vs, lenA]; omega), ite_eq_right (by omega), show p1.off + k = off by omega])
    rwa [hE]
  have hOutVal0 (off) (hoffLt : off < C.length) (hOut : off = p3.off) : coeff (st (idx off)).fOut = 0 := by
    rw [hOutEq (idx off)]; let e := edgeOfAdjacent (adjacent_of_face D (st (idx off)).fOut
      (a := C.vertex (idx off)) (b := C.vertex (finRotate C.length (idx off)))
      (by obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st (idx off)).fOut_dir; rwa [← er.dr.hNext _] at hne)
      (by rw [(st (idx off)).fOut_val]; simp [C, st]) (by rw [(st (idx off)).fOut_val, ← er.dr.hNext _]; simp [C, st]))
    change (if e.val ∈ edgeSet then (1 : ZMod 2) else 0) = 0; by_contra hne
    have hMemE : e.val ∈ edgeSet := by by_contra hn; exact hne (ite_eq_right hn)
    obtain ⟨k, _, hk⟩ := mem_image.mp hMemE
    have hNI : finRotate C.length (idx off) = idx ((off + 1) % C.length) := Fin.ext (by rw [finRotate_val]; dsimp [idx]; rw [mod_add_mod, add_mod_mod, Nat.add_assoc])
    have hSet : ({C.vertex (idx off), C.vertex (idx ((off + 1) % C.length))} : Finset _) = {vs[k.val]'k.isLt, vs[(k.val + 1) % vs.length]'(mod_lt _ (by omega))} := by rw [← hNI]; exact hk.symm
    have hNotDA (z) : C.vertex (idx z) ≠ a := fun h => disjoint_left.mp (disjoint_shell_deep D) (er.dr.hS _) (h ▸ haD)
    have hL : vs.length = lenA + 1 := by simp [vs]
    have hkNe0 : k.val ≠ 0 := fun hk0 => by
      have haM : a ∈ ({C.vertex (idx off), C.vertex (idx ((off + 1) % C.length))} : Finset _) := by
        rw [hSet, show vs[k.val]'k.isLt = a from Option.some.inj (by rw [← List.getElem?_eq_getElem k.isLt, hk0]; rfl)]; simp
      simp only [mem_insert, Finset.mem_singleton] at haM; exact haM.elim (hNotDA _ ∘ Eq.symm) (hNotDA _ ∘ Eq.symm)
    have hkNeL : k.val ≠ lenA := fun hkl => by
      have haM : a ∈ ({C.vertex (idx off), C.vertex (idx ((off + 1) % C.length))} : Finset _) := by rw [hSet, hvsWrap k.val k.isLt, ite_eq_left hkl]; simp
      simp only [mem_insert, Finset.mem_singleton] at haM; exact haM.elim (hNotDA _ ∘ Eq.symm) (hNotDA _ ∘ Eq.symm)
    rw [show vs[k.val]'k.isLt = C.vertex (idx (p1.off + (k.val - 1))) by simpa [show k.val - 1 + 1 = k.val by omega] using hvsSucc (k.val - 1) (by omega) (by omega),
        hvsWrap k.val k.isLt, ite_eq_right hkNeL] at hSet
    have hm1 : C.vertex (idx off) ∈ ({C.vertex (idx (p1.off + (k.val - 1))), C.vertex (idx (p1.off + k.val))} : Finset _) := by rw [← hSet]; simp
    have hm2 : C.vertex (idx ((off + 1) % C.length)) ∈ ({C.vertex (idx (p1.off + (k.val - 1))), C.vertex (idx (p1.off + k.val))} : Finset _) := by rw [← hSet]; simp
    simp only [mem_insert, Finset.mem_singleton] at hm1 hm2
    have h1 := hm1.imp (fun h => hidx_inj hoffLt (by have := p3.hoffLt; omega) (C.vertex_injective h)) (fun h => hidx_inj hoffLt (by have := p3.hoffLt; omega) (C.vertex_injective h))
    have h2 := hm2.imp (fun h => hidx_inj (mod_lt _ C.length_pos) (by have := p3.hoffLt; omega) (C.vertex_injective h)) (fun h => hidx_inj (mod_lt _ C.length_pos) (by have := p3.hoffLt; omega) (C.vertex_injective h))
    by_cases hc : off + 1 < C.length
    · rw [mod_eq_of_lt hc] at h2; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    · have hGe4 : 4 ≤ C.length := er.dr.hGe4; have hOffE : off + 1 = C.length := by omega
      rw [hOffE, Nat.mod_self] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> (dsimp [lenA] at *; omega)
  have hDdsV_eq_a (o m) (q : CycleDDSStep D C st i0) (hO : q.off = o) (hQ : q.u = a) (hm : m < (st (idx o)).ddsV.length)
      (hEqA : (st (idx o)).ddsV[m]'hm = a) : m = q.r := by
    cases q with | mk oq hoq rq hrq =>
      dsimp only [CycleDDSStep.off, CycleDDSStep.u, CycleDDSStep.r] at hO hQ ⊢; subst hO
      exact (List.Nodup.getElem_inj_iff (ddsV_nodup (er.dr.hS _) (st (idx oq)))).mp (hEqA.trans hQ.symm)
  have hP2_in : coeff p2.face = 1 := by
    by_cases hLt : p2.off < p3.off
    · refine (hChainDown (idx p2.off) p2.r p2.hrLt fun m hm hml => ?_).trans (hOutVal p2.off p2.hoffLt ⟨h12le, hLt⟩)
      by_cases hEq1 : p2.off = p1.off
      · left; have hr12 : p1.r < p2.r := ((hMono t1 t2 (by omega) (by omega) h12).resolve_left (by change ¬p1.off < p2.off; omega)).2
        intro hEqA; have := hDdsV_eq_a p2.off m p1 hEq1.symm rfl (by rw [(st (idx p2.off)).hLen]; omega) hEqA; omega
      · right; exact ⟨fun h => hEq1 (hidx_inj p2.hoffLt p1.hoffLt h), fun h => by have := hidx_inj p2.hoffLt p3.hoffLt h; omega⟩
    · have hE23 : p2.off = p3.off := by omega
      have hr23 : p2.r < p3.r := ((hMono t2 t3 (by omega) (by omega) h23).resolve_left (by change ¬p2.off < p3.off; omega)).2
      refine (hChainUp (idx p2.off) p2.r p2.hrLt fun m hm => ?_).trans (hInVal p2.off p2.hoffLt ⟨by omega, by omega⟩)
      left; intro hEqA; have hr2 : p2.r < (st (idx p2.off)).ddsF.length := p2.hrLt
      have := hDdsV_eq_a p2.off m p3 hE23.symm haEq.symm (by rw [(st (idx p2.off)).hLen]; omega) hEqA; omega
  have hP4_out : coeff p4.face = 0 := by
    by_cases hGt : p3.off < p4.off
    · refine hZ.2.2 (C.vertex (idx p4.off)) (er.dr.hS _) (fun e hMe => ?_) p4.face
        (by change C.vertex (idx p4.off) ∈ ((st (idx p4.off)).ddsF[p4.r]'p4.hrLt).val; rw [(st (idx p4.off)).ddsF_verts p4.r p4.hrLt]; exact Finset.mem_insert_self _ _)
      by_contra hne
      rcases (hvsMem_iff _).mp (hcycSub e hne hMe) with h | ⟨q, hq, h⟩
      · exact disjoint_left.mp (disjoint_shell_deep D) (er.dr.hS _) (h ▸ haD)
      · have hq' : q < p3.off - p1.off + 1 := hq
        have hp13 : p1.off < p3.off := h13_lt
        have hp3L : p3.off < C.length := p3.hoffLt
        have hEqO : p4.off = p1.off + q := hidx_inj p4.hoffLt (by omega) (C.vertex_injective h.symm)
        omega
    · have hE34 : p4.off = p3.off := by omega
      have hr34 : p3.r < p4.r := ((hMono t3 t4 (by omega) h4 h34).resolve_left (by change ¬p3.off < p4.off; omega)).2
      refine (hChainDown (idx p4.off) p4.r p4.hrLt fun m hm hml => ?_).trans (hOutVal0 p4.off p4.hoffLt hE34)
      left; intro hEqA; have := hDdsV_eq_a p4.off m p3 hE34.symm haEq.symm (by rw [(st (idx p4.off)).hLen]; omega) hEqA; omega
  have hBTouch : ∀ e, b ∈ e.val → cyc e = 0 := fun e hbE => by
    by_contra hne
    rcases (hvsMem_iff _).mp (hcycSub e hne hbE) with hEq | ⟨_, _, hEq⟩
    · exact hab hEq
    · exact disjoint_left.mp (disjoint_shell_deep D) (hEq ▸ er.dr.hS _) hbD
  have hEq := hZ.2.1 b (DeepSites_subset_interior D hbD) hBTouch p2.face p4.face
    (by change p2.u ∈ ((st (idx p2.off)).ddsF[p2.r]'p2.hrLt).val; rw [(st _).ddsF_verts p2.r p2.hrLt]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (by change b ∈ ((st (idx p4.off)).ddsF[p4.r]'p4.hrLt).val; rw [(st _).ddsF_verts p4.r p4.hrLt]
        have hB4 : b = (st (idx p4.off)).ddsV[p4.r]'(cycleDDSStep_idx_lt p4).1 := hbEq
        rw [hB4]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  rw [hP2_in, hP4_out] at hEq; exact one_ne_zero hEq

/-! #### Compact `d = 4, f ∈ {1, 2}` Walk Extraction Helpers -/

private def sortTriple (a b c : Nat) : Nat × Nat × Nat :=
  let x := min a (min b c); let z := max a (max b c); (x, a + b + c - x - z, z)

private lemma sortTriple_props {a b c d : Nat} (ha : a < d) (hb : b < d) (hc : c < d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sortTriple a b c ∈ allTriples d ∧
    (∀ v, triHasVert (sortTriple a b c) v = true ↔ (v = a ∨ v = b ∨ v = c)) ∧
    (∀ u v, (triEdges (sortTriple a b c)).contains (normPair u v) = true ↔
      u ≠ v ∧ (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c)) := by
  have hOrd : (sortTriple a b c).1 < (sortTriple a b c).2.1 ∧ (sortTriple a b c).2.1 < (sortTriple a b c).2.2 ∧
      (sortTriple a b c).2.2 < d ∧
      ((sortTriple a b c).1 = a ∧ (sortTriple a b c).2.1 = b ∧ (sortTriple a b c).2.2 = c ∨
       (sortTriple a b c).1 = a ∧ (sortTriple a b c).2.1 = c ∧ (sortTriple a b c).2.2 = b ∨
       (sortTriple a b c).1 = b ∧ (sortTriple a b c).2.1 = a ∧ (sortTriple a b c).2.2 = c ∨
       (sortTriple a b c).1 = b ∧ (sortTriple a b c).2.1 = c ∧ (sortTriple a b c).2.2 = a ∨
       (sortTriple a b c).1 = c ∧ (sortTriple a b c).2.1 = a ∧ (sortTriple a b c).2.2 = b ∨
       (sortTriple a b c).1 = c ∧ (sortTriple a b c).2.1 = b ∧ (sortTriple a b c).2.2 = a) := by
    unfold sortTriple; dsimp only; rcases lt_or_gt_of_ne hab with h1|h1 <;> rcases lt_or_gt_of_ne hac with h2|h2 <;> rcases lt_or_gt_of_ne hbc with h3|h3 <;> omega
  obtain ⟨h1, h2, h3, hP⟩ := hOrd
  refine ⟨by unfold allTriples; simp only [mem_flatMap, mem_range, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq]
             exact ⟨_, by omega, _, by omega, _, h3, ⟨h1, h2⟩, rfl⟩,
    fun v => by unfold triHasVert; simp only [Bool.or_eq_true, beq_iff_eq]; rcases hP with ⟨p1,p2,p3⟩|⟨p1,p2,p3⟩|⟨p1,p2,p3⟩|⟨p1,p2,p3⟩|⟨p1,p2,p3⟩|⟨p1,p2,p3⟩ <;> simp [p1,p2,p3] <;> tauto,
    fun u v => by simp only [contains_iff_mem, triEdges, mem_cons, List.not_mem_nil, or_false]; unfold normPair
                  rcases hP with ⟨p1,p2,p3⟩|⟨p1,p2,p3⟩|⟨p1,p2,p3⟩|⟨p1,p2,p3⟩|⟨p1,p2,p3⟩|⟨p1,p2,p3⟩ <;> (simp only [p1,p2,p3]; split_ifs <;> constructor <;> intro h <;> (try rcases h with h|h|h) <;> simp_all <;> omega)⟩

private theorem perm_in_chooseK {α : Type} [DecidableEq α] :
    ∀ (pool sub : List α), sub.Nodup → (∀ x ∈ sub, x ∈ pool) →
      ∃ ts ∈ chooseK sub.length pool, ts.Perm sub
  | _, [], _, _ => ⟨[], by simp [chooseK], List.Perm.nil⟩
  | [], y::ys, _, hSub => by exact absurd (hSub y (by simp)) (by simp)
  | x::xs, sub, hNd, hSub => by
    by_cases hx : x ∈ sub
    · obtain ⟨ts, htsM, htsP⟩ := perm_in_chooseK xs (sub.erase x) (hNd.erase x)
        (fun y hy => (mem_cons.mp (hSub y (List.mem_of_mem_erase hy))).resolve_left (fun he => by
          subst he; exact (List.Nodup.not_mem_erase hNd) hy))
      refine ⟨x :: ts, ?_, (htsP.cons x).trans (List.perm_cons_erase hx).symm⟩
      have hL : sub.length = (sub.erase x).length + 1 := by rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega
      rw [hL, chooseK]; exact mem_append.mpr (Or.inl (mem_map.mpr ⟨ts, htsM, rfl⟩))
    · obtain ⟨ts, htsM, htsP⟩ := perm_in_chooseK xs sub hNd (fun y hy => (mem_cons.mp (hSub y hy)).resolve_left (fun he => hx (he ▸ hy)))
      refine ⟨ts, ?_, htsP⟩
      cases hL : sub.length with
      | zero => rw [hL] at htsM; simpa [chooseK] using htsM
      | succ m => rw [chooseK]; rw [hL] at htsM; exact mem_append.mpr (Or.inr htsM)

private def gapList (s K' : Nat) (sOff : Nat → Nat) : List Nat :=
  (List.range s).map fun t => (sOff ((t + 1) % s) + K' - sOff t) % K'

private lemma gapList_at {s K' : Nat} {sOff : Nat → Nat} (t : Nat) (ht : t < s)
    (h1 : sOff t < K') (h2 : sOff ((t + 1) % s) < K') :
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

private lemma compHArray_size (g : List Nat) (K' : Nat) : (compHArray g K').size = K' := by
  unfold compHArray
  have hGen : ∀ (ts : List Nat) (a : Array Nat), a.size = K' →
      (ts.foldl (fun acc t => let i := compPos g K' t; acc.set! i (acc.getD i 0 + 1)) a).size = K' := by
    intro ts; induction ts with | nil => exact fun _ h => h | cons _ rest ih => exact fun a h => ih _ (by simp [h])
  exact hGen _ _ (by simp)

private lemma compHArray_getD {g : List Nat} {K' : Nat} (_hKP : 0 < K') {i : Nat} (hi : i < K') :
    (compHArray g K').getD i 0 = 3 + ((List.range g.length).filter fun t => compPos g K' t == i).length := by
  unfold compHArray
  have hGen : ∀ (ts : List Nat) (a : Array Nat), a.size = K' →
      (ts.foldl (fun acc t => let j := compPos g K' t; acc.set! j (acc.getD j 0 + 1)) a).getD i 0 =
        a.getD i 0 + (ts.filter fun t => compPos g K' t == i).length := by
    intro ts; induction ts with
    | nil => intro a _; simp
    | cons t rest ih =>
      intro a hSz; rw [List.foldl_cons, ih _ (by simp [hSz]), List.filter_cons]
      have hStep : (a.set! (compPos g K' t) (a.getD (compPos g K' t) 0 + 1)).getD i 0 =
          a.getD i 0 + if compPos g K' t == i then 1 else 0 := by
        have hSzS : (a.set! (compPos g K' t) (a.getD (compPos g K' t) 0 + 1)).size = K' := by simp [hSz]
        have hGetD (b : Array Nat) (hb : b.size = K') (j : Nat) (hj : j < K') : b.getD j 0 = b[j]'(hb.symm ▸ hj) := by
          unfold Array.getD; rw [dite_eq_left (hb.symm ▸ hj)]; rfl
        rw [hGetD _ hSzS i hi, getElem_set!_eq a (compPos g K' t) _ i (hSz.symm ▸ hi), hGetD a hSz i hi]
        by_cases hE : i = compPos g K' t
        · rw [ite_eq_left hE]; have hC : (compPos g K' t == i) = true := beq_iff_eq.mpr hE.symm
          simp only [hC, ↓reduceIte]
          exact congrArg (· + 1) ((hGetD a hSz (compPos g K' t) (hE ▸ hi)).trans (by congr 1; exact hE.symm))
        · have hB : (compPos g K' t == i) = false := beq_false_of_ne (Ne.symm hE); simp [hE, hB]
      rw [hStep]; cases hB : (compPos g K' t == i) <;> simp; omega
  simpa [Array.getD, hi] using hGen (List.range g.length) (Array.replicate K' 3) (by simp)

private theorem evalWalkComp_some {d K' s dMin dMax tL : Nat} (hKP : 0 < K') (hsP : 0 < s)
    {T dInt : List Nat} {es : List (Nat × Nat)} {no477 : Bool} (hTL : T.length = s)
    (sOff sR : Nat → Nat) (hLt : ∀ t < s, sOff t < K') (h0 : sOff 0 = 0) (htL : tL < s)
    (hM : ∀ t < tL, sOff t ≤ sOff (t + 1)) (hP : 0 < sOff tL) (hZ : ∀ t, tL < t → t < s → sOff t = 0)
    (hR0 : ∀ t < s, sOff ((t + s - 1) % s) ≠ sOff t → sR t = 0)
    (hRSucc : ∀ t < s, sOff t = sOff ((t + 1) % s) → sR ((t + 1) % s) = sR t + 1)
    (hRunNoDup : ∀ t < s, ∀ m ≤ sR t, ∀ j < s, sOff j = sOff t → sR j = m → T.getD j 0 ≠ T.getD ((t + 1) % s) 0)
    (hDegBnd : ∀ z < d, let dg := dInt.getD z 0 + ((List.range K').filter (compShellSees T (gapList s K' sOff) K' z)).length; dMin ≤ dg ∧ dg ≤ dMax)
    (hNo477 : no477 = true →
      let degs := (List.range d).map fun z => dInt.getD z 0 + ((List.range K').filter (compShellSees T (gapList s K' sOff) K' z)).length
      ¬ (degs.count 4 ≥ 1 ∧ degs.count 7 ≥ 2)) :
    let g := gapList s K' sOff
    g ∈ compositions s K' ∧ (∀ t < s, compPos g K' t = sOff t) ∧
    evalWalkComp d T dInt es K' dMin dMax false no477 g = some (canonHShell (compHArray g K')) := by
  intro g; obtain ⟨hSum, hPos⟩ := gapList_sum_pos hKP hsP hLt h0 htL hM hP hZ
  have hGapNe0 (t) (ht : t < s) : 0 < g.getD t 0 ↔ sOff t ≠ sOff ((t + 1) % s) := by
    rw [gapList_at t ht (hLt t ht) (hLt _ (mod_lt _ hsP))]; have := hLt t ht; have := hLt ((t + 1) % s) (mod_lt _ hsP); split_ifs <;> omega
  refine ⟨mem_compositions s K' g hsP (by simp [g, gapList]) hSum, hPos, ?_⟩
  have hFindEx : ((List.range s).find? fun t => 0 < g.getD ((t + s - 1) % s) 0).isSome = true := by
    rw [List.find?_isSome]; refine ⟨(tL + 1) % s, mem_range.mpr (mod_lt _ hsP), decide_eq_true ?_⟩
    rw [mod_succ_pred htL, gapList_at tL htL (hLt tL htL) (hLt _ (mod_lt _ hsP))]
    have hN0 : sOff ((tL + 1) % s) = 0 := by
      by_cases h : tL + 1 < s; · rw [mod_eq_of_lt h]; exact hZ _ (by omega) h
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
  have hN4 : (no477 && (decide (1 ≤ ((List.range d).map fun z => dInt.getD z 0 + ((List.range K').filter (compShellSees T g K' z)).length).count 4) &&
      decide (2 ≤ ((List.range d).map fun z => dInt.getD z 0 + ((List.range K').filter (compShellSees T g K' z)).length).count 7))) = false := by
    cases h4 : no477 with | false => simp | true =>
      simp only [Bool.true_and]; apply Bool.eq_false_iff.mpr; intro hT'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hT'; exact hNo477 h4 hT'
  rw [hRunTrue, hBnd]; simp only [Bool.not_true, Bool.false_eq_true, Bool.false_and, ↓reduceIte]; rw [hN4]; simp

private lemma prev_pos_ddsF {D : RVC} (dr : RingData D) {i a0 : Fin dr.C.length}
    (_h0 : (dr.st i).ddsF.length = 0) (ha0 : 0 < (dr.st a0).ddsF.length) :
    ∃ k, 0 < k ∧ k < dr.C.length ∧ 0 < (dr.stAt (i.val + dr.C.length - k)).ddsF.length ∧
      (∀ j, 0 < j → j < k → (dr.stAt (i.val + dr.C.length - j)).ddsF.length = 0) ∧
      (dr.stAt (i.val + dr.C.length - k)).vR = (dr.st i).vL := by
  have hCP := dr.C.length_pos
  let d0 := (i.val + dr.C.length - a0.val) % dr.C.length
  have hd0Pos : 0 < d0 := by
    by_contra h; have h0 : d0 = 0 := by omega
    have hEq := cyc_shift a0.isLt i.isLt
    change (a0.val + d0) % dr.C.length = i.val at hEq
    rw [h0, Nat.add_zero, mod_eq_of_lt a0.isLt] at hEq
    have hE : i = a0 := Fin.ext hEq.symm
    subst hE; omega
  have hEx : ∃ k, 0 < k ∧ k < dr.C.length ∧ 0 < (dr.stAt (i.val + dr.C.length - k)).ddsF.length :=
    ⟨d0, hd0Pos, mod_lt _ hCP, by
      have hEq : dr.fin (i.val + dr.C.length - d0) = a0 := Fin.ext (by
        dsimp [RingData.fin, d0]; rw [Nat.zero_add]
        have hiL := i.isLt; have haL := a0.isLt
        have hd0_eq : (i.val + dr.C.length - a0.val) % dr.C.length = if a0.val ≤ i.val then i.val - a0.val else i.val + dr.C.length - a0.val := by
          split_ifs with c
          · rw [show i.val + dr.C.length - a0.val = (i.val - a0.val) + dr.C.length by omega, add_mod_right, mod_eq_of_lt (by omega)]
          · exact mod_eq_of_lt (by omega)
        rw [hd0_eq]; split_ifs with c
        · rw [show i.val + dr.C.length - (i.val - a0.val) = a0.val + dr.C.length by omega, add_mod_right, mod_eq_of_lt haL]
        · rw [show i.val + dr.C.length - (i.val + dr.C.length - a0.val) = a0.val by omega, mod_eq_of_lt haL])
      rwa [st_val dr hEq (fun _ x => x.ddsF.length)]⟩
  let k := Nat.find hEx; have ⟨hkP, hkL, hkNZ⟩ := Nat.find_spec hEx
  refine ⟨k, hkP, hkL, hkNZ, fun j h1 h2 => by_contra fun hnz => Nat.find_min hEx h2 ⟨h1, by omega, Nat.pos_of_ne_zero hnz⟩, ?_⟩
  have hCh := zero_chain_vRL dr (i.val + dr.C.length - k) k (fun j h1 h2 => by
    have hEq : dr.fin (i.val + dr.C.length - k + j) = dr.fin (i.val + dr.C.length - (k - j)) := dr.fin_eq (by congr 1; omega)
    rw [st_val dr hEq (fun _ x => x.ddsF.length)]
    exact by_contra fun hnz => Nat.find_min hEx (by omega) ⟨by omega, by omega, Nat.pos_of_ne_zero hnz⟩) hkP
  exact hCh.trans (st_val dr (Fin.ext (by dsimp [RingData.fin]; rw [Nat.zero_add, show i.val + dr.C.length - k + k = i.val + dr.C.length by omega, add_mod_right, mod_eq_of_lt i.isLt])) (fun _ x => x.vL))

private lemma second_face_deep {D : RVC} (fc : D.Face) {u v : Fin D.m}
    (huD : u ∈ DeepSites D) (hvD : v ∈ DeepSites D) (huv : u ≠ v) (huf : u ∈ fc.val) (hvf : v ∈ fc.val) :
    ∃ fc2 : D.Face, fc2 ≠ fc ∧ u ∈ fc2.val ∧ v ∈ fc2.val ∧ (fc2 ∈ ddsFaces D ∨ fc2 ∈ dddFaces D) ∧
      (∀ g : D.Face, u ∈ g.val → v ∈ g.val → g = fc ∨ g = fc2) := by
  classical
  obtain ⟨fc2, hne, hu2, hv2⟩ := interior_edge_second_face_of_mem D (DeepSites_subset_interior D huD) fc huf hvf huv
  have hCls : fc2 ∈ ddsFaces D ∨ fc2 ∈ dddFaces D := by
    have hGe : 2 ≤ (fc2.val ∩ DeepSites D).card := (card_pair huv) ▸ card_le_card (fun x hx => by
      simp only [mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨‹_›, ‹_›⟩)
    have hLe : (fc2.val ∩ DeepSites D).card ≤ 3 := (card_le_card inter_subset_left).trans fc2.card.le
    interval_cases hC : (fc2.val ∩ DeepSites D).card
    · exact Or.inl (Finset.mem_filter.mpr ⟨mem_univ _, hC⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨mem_univ _, hC⟩)
  refine ⟨fc2, hne, hu2, hv2, hCls, fun g hgu hgv => ?_⟩
  by_contra hNo; push Not at hNo
  let e := edgeOfAdjacent (adjacent_of_face D fc huv huf hvf)
  have hTwo := touching_faces_card_le_two D.normalizedCover e
  have h3 : 3 ≤ (Finset.univ.filter fun f => touch f e).card := by
    have hSub : ({fc, fc2, g} : Finset D.Face) ⊆ Finset.univ.filter fun f => touch f e := fun f hf =>
      Finset.mem_filter.mpr ⟨mem_univ _, by simp only [mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl|rfl|rfl <;> simp [touch, e, edgeOfAdjacent, Finset.insert_subset_iff, *]⟩
    have hc := card_le_card hSub
    rwa [card_insert_of_notMem (by simp [hne.symm, hNo.1.symm]), card_insert_of_notMem (by simp [hNo.2.symm]), card_singleton] at hc
  omega

private structure WalkCtx (D : RVC) (dr : RingData D) (d s : Nat) where
  hsP : 0 < s
  stp : List (CycleDDSStep D dr.C dr.st 0)
  hStpLen : stp.length = s
  hMono : ∀ t1 t2 (h1 : t1 < stp.length) (h2 : t2 < stp.length), t1 < t2 →
    (stp[t1]'h1).off < (stp[t2]'h2).off ∨ ((stp[t1]'h1).off = (stp[t2]'h2).off ∧ (stp[t1]'h1).r < (stp[t2]'h2).r)
  hCov : ∀ o, o < dr.C.length → ∀ r, r < (dr.stAt o).ddsF.length → ∃ t, ∃ (ht : t < stp.length), (stp[t]'ht).off = o ∧ (stp[t]'ht).r = r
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
  hW0At : ∀ t (ht : t < s), W0.getD t 0 = eD.idxOf (stp[t]'(hStpLen.symm ▸ ht)).u
  hW0Lt : ∀ x ∈ W0, x < d
  hDflt : Fin D.m

private abbrev WalkCtx.step {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s) (t : Nat) :
    CycleDDSStep D dr.C dr.st 0 := ctx.stp[t % ctx.stp.length]'(mod_lt _ (ctx.hStpLen.symm ▸ ctx.hsP))

private lemma WalkCtx.step_eq {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s) (t : Nat) :
    ctx.step t = ctx.stp[t % s]'(ctx.hStpLen.symm ▸ mod_lt t ctx.hsP) := by
  dsimp only [WalkCtx.step]; congr 1; exact congrArg (t % ·) ctx.hStpLen

private lemma WalkCtx.covSh {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s) {sh o r : Nat}
    (hSh : sh < s) (ho : o < dr.C.length) (hr : r < (dr.stAt o).ddsF.length) :
    ∃ t < s, (ctx.step (sh + t)).off = o ∧ (ctx.step (sh + t)).r = r := by
  obtain ⟨t0, ht0, hO, hR⟩ := ctx.hCov o ho r hr; have ht0s : t0 < s := ht0.trans_eq ctx.hStpLen
  have hS : ctx.step (sh + (t0 + s - sh) % s) = ctx.stp[t0]'ht0 := by
    rw [ctx.step_eq]; congr 1; rw [add_mod_mod, show sh + (t0 + s - sh) = t0 + s by omega, add_mod_right, mod_eq_of_lt ht0s]
  exact ⟨(t0 + s - sh) % s, mod_lt _ ctx.hsP, by rw [hS]; exact ⟨hO, hR⟩⟩

private lemma WalkCtx.idxLt {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s) {z : Fin D.m} (hz : z ∈ DeepSites D) :
    ctx.eD.idxOf z < d := (List.idxOf_lt_length_of_mem ((ctx.heD_mem z).mpr hz)).trans_eq ctx.heD_len

private lemma WalkCtx.idxGetD {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s) {z : Fin D.m} (hz : z ∈ DeepSites D) :
    ctx.eD.getD (ctx.eD.idxOf z) ctx.hDflt = z := by
  have hi := List.idxOf_lt_length_of_mem ((ctx.heD_mem z).mpr hz); simp [List.getD, hi]

private lemma step_u_eq {D : RVC} {dr : RingData D} (p : CycleDDSStep D dr.C dr.st 0) {o r : Nat}
    (ho : p.off = o) (hr : p.r = r) (hr' : r < (dr.stAt o).ddsF.length) :
    p.u = (dr.stAt o).ddsV[r]'(by rw [(dr.stAt o).hLen]; omega) := by
  cases p; dsimp only at ho hr; subst ho hr; rfl

private lemma step_v_eq {D : RVC} {dr : RingData D} (p : CycleDDSStep D dr.C dr.st 0) {o r : Nat}
    (ho : p.off = o) (hr : p.r = r) (hr' : r < (dr.stAt o).ddsF.length) :
    p.v = (dr.stAt o).ddsV[r + 1]'(by rw [(dr.stAt o).hLen]; omega) := by
  cases p; dsimp only at ho hr; subst ho hr; rfl

private lemma step_face_eq {D : RVC} {dr : RingData D} (p : CycleDDSStep D dr.C dr.st 0) {o r : Nat}
    (ho : p.off = o) (hr : p.r = r) (hr' : r < (dr.stAt o).ddsF.length) :
    p.face = (dr.stAt o).ddsF[r]'hr' := by cases p; dsimp only at ho hr; subst ho hr; rfl

private lemma step_u_vL {D : RVC} {dr : RingData D} (p : CycleDDSStep D dr.C dr.st 0) {o : Nat}
    (ho : p.off = o) (h0 : p.r = 0) : p.u = (dr.stAt o).vL := by
  have hL : 0 < (dr.stAt o).ddsF.length := by have := p.hrLt; rw [ho, h0] at this; exact this
  have hh := (dr.stAt o).ddsV_head; rw [list_head_getElem _ (by rw [(dr.stAt o).hLen]; omega)] at hh
  exact (step_u_eq p ho h0 hL).trans (Option.some.inj hh)

private lemma step_v_vR {D : RVC} {dr : RingData D} (p : CycleDDSStep D dr.C dr.st 0) {o : Nat}
    (ho : p.off = o) (hE : p.r + 1 = (dr.stAt o).ddsF.length) : p.v = (dr.stAt o).vR := by
  have hL : p.r < (dr.stAt o).ddsF.length := by omega
  have hh := (dr.stAt o).ddsV_last; rw [list_getLast_getElem _ (by rw [(dr.stAt o).hLen]; omega)] at hh
  exact (step_v_eq p ho rfl hL).trans ((by congr 1; rw [(dr.stAt o).hLen]; omega : _ = (dr.stAt o).ddsV[(dr.stAt o).ddsV.length - 1]'(by rw [(dr.stAt o).hLen]; omega)).trans (Option.some.inj hh))

private lemma walkCtx_zOf {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s)
    (mp : List Nat) (hNd : mp.Nodup) (hLn : mp.length = d) (hLt : ∀ x ∈ mp, x < d) :
    let zOf v := ctx.eD.getD (mp.getD v 0) ctx.hDflt
    (∀ x < d, x ∈ mp) ∧ (∀ v < d, zOf v ∈ DeepSites D) ∧
    (∀ u v, u < d → v < d → zOf u = zOf v → u = v) ∧
    (∀ {z}, z ∈ DeepSites D → ∃ v < d, zOf v = z) := by
  intro zOf
  have hSurj : ∀ x < d, x ∈ mp := fun x hx => by
    have hTo : mp.toFinset = Finset.range d := eq_of_subset_of_card_le (fun y hy => Finset.mem_range.mpr (hLt y (mem_toFinset.mp hy))) (by rw [Finset.card_range, toFinset_card_of_nodup hNd, hLn])
    exact mem_toFinset.mp (hTo.symm ▸ Finset.mem_range.mpr hx)
  have hZMem (v) (hv : v < d) : zOf v ∈ DeepSites D := by
    have hvL : v < mp.length := by omega
    have hM := hLt (mp[v]'hvL) (getElem_mem hvL)
    have hE : mp.getD v 0 < ctx.eD.length := by rw [getD0 hvL, ctx.heD_len]; exact hM
    exact (ctx.heD_mem _).mp (by rw [show zOf v = ctx.eD[mp.getD v 0]'hE by dsimp [zOf]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hE]; rfl]; exact getElem_mem hE)
  have hZInj (u v) (hu : u < d) (hv : v < d) (he : zOf u = zOf v) : u = v := by
    have hmu := hLt (mp[u]'(by omega)) (getElem_mem (by omega)); have hmv := hLt (mp[v]'(by omega)) (getElem_mem (by omega))
    have hE1 : ctx.eD.getD (mp.getD u 0) ctx.hDflt = ctx.eD[mp[u]'(by omega)]'(by rw [ctx.heD_len]; exact hmu) := by
      rw [getD0 (by omega : u < mp.length), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ctx.heD_len]; exact hmu)]; rfl
    have hE2 : ctx.eD.getD (mp.getD v 0) ctx.hDflt = ctx.eD[mp[v]'(by omega)]'(by rw [ctx.heD_len]; exact hmv) := by
      rw [getD0 (by omega : v < mp.length), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ctx.heD_len]; exact hmv)]; rfl
    exact (List.Nodup.getElem_inj_iff hNd).mp ((List.Nodup.getElem_inj_iff ctx.heD_nd).mp (hE1.symm.trans (he.trans hE2)))
  exact ⟨hSurj, hZMem, hZInj, fun {z} hz => let hx := ctx.idxLt hz; let v := mp.idxOf (ctx.eD.idxOf z)
    ⟨v, hLn ▸ List.idxOf_lt_length_of_mem (hSurj _ hx), by dsimp [zOf]; rw [getD0 (List.idxOf_lt_length_of_mem (hSurj _ hx)), List.getElem_idxOf, ctx.idxGetD hz]⟩⟩

private lemma walkCtx_rotAt {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s) (a k : Nat)
    (ha : a < s) (hk : k < s) : (ctx.W0.drop a ++ ctx.W0.take a).getD k 0 = ctx.W0.getD ((a + k) % s) 0 := by
  have hD : (ctx.W0.drop a).length = s - a := by simp [ctx.hW0Len]
  have hT : (ctx.W0.take a).length = a := by simp [ctx.hW0Len]; omega
  rw [getD0 (by rw [List.length_append, hD, hT]; omega)]
  by_cases c : k < s - a
  · rw [List.getElem_append_left (by rw [hD]; exact c), List.getElem_drop, mod_eq_of_lt (by omega), getD0 (by rw [ctx.hW0Len]; omega)]
  · rw [List.getElem_append_right (by rw [hD]; omega), List.getElem_take,
        show a + k = (k - (s - a)) + s by omega, add_mod_right, mod_eq_of_lt (by omega), getD0 (by rw [ctx.hW0Len]; omega)]
    congr 1; omega

private lemma WalkCtx.lexLt {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s) {t1 t2 : Nat}
    (h1 : t1 < ctx.stp.length) (h2 : t2 < ctx.stp.length)
    (hL : (ctx.stp[t1]'h1).off < (ctx.stp[t2]'h2).off ∨ ((ctx.stp[t1]'h1).off = (ctx.stp[t2]'h2).off ∧ (ctx.stp[t1]'h1).r < (ctx.stp[t2]'h2).r)) : t1 < t2 := by
  by_contra hGe; rcases eq_or_lt_of_le (Nat.le_of_not_lt hGe) with rfl | hGt
  · rcases hL with h | ⟨_, h⟩ <;> omega
  · rcases ctx.hMono t2 t1 h2 h1 hGt with h | ⟨hE, h⟩ <;> rcases hL with h' | ⟨hE', h'⟩ <;> omega

private lemma walkCtx_stepMatch {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s)
    (sh : Nat) (mp T : List Nat) (hSh : sh < s) (hNd : mp.Nodup) (hLn : mp.length = d) (hLt : ∀ x ∈ mp, x < d)
    (hRel : (ctx.W0.drop sh ++ ctx.W0.take sh).map mp.idxOf = T) :
    let zOf v := ctx.eD.getD (mp.getD v 0) ctx.hDflt
    T.length = s ∧ (∀ k < s, T.getD k 0 < d) ∧ (∀ k < s, (ctx.step (sh + k)).u = zOf (T.getD k 0)) ∧
    (∀ k < s, (ctx.step (sh + k)).v = zOf (T.getD ((k + 1) % s) 0)) ∧ (∀ v < d, deepBranchCount D (zOf v) = T.count v) := by
  have hsP := ctx.hsP; have ⟨hMpS, hZMem, hZInj, _⟩ := walkCtx_zOf ctx mp hNd hLn hLt
  have hTL : T.length = s := by rw [← hRel, length_map, List.length_append, List.length_drop, List.length_take, ctx.hW0Len]; omega
  have hTAt (k) (hk : k < s) : T.getD k 0 = mp.idxOf (ctx.W0.getD ((sh + k) % s) 0) := by
    rw [← hRel, getD0 (by rw [length_map]; simp [ctx.hW0Len]; omega), getElem_map, ← getD0 (by simp [ctx.hW0Len]; omega), walkCtx_rotAt ctx sh k hSh hk]
  have hTLt (k) (hk : k < s) : T.getD k 0 < d := by
    rw [hTAt k hk, ctx.hW0At _ (mod_lt _ hsP)]; exact (List.idxOf_lt_length_of_mem (hMpS _ (ctx.idxLt (ctx.hU_mem _ _)))).trans_eq hLn
  have hUAt (k) (hk : k < s) : (ctx.step (sh + k)).u = ctx.eD.getD (mp.getD (T.getD k 0) 0) ctx.hDflt := by
    rw [hTAt k hk, ctx.hW0At _ (mod_lt _ hsP), ctx.step_eq]
    have hV : mp.idxOf (ctx.eD.idxOf (ctx.stp[(sh + k) % s]'(ctx.hStpLen.symm ▸ mod_lt _ hsP)).u) < mp.length :=
      List.idxOf_lt_length_of_mem (hMpS _ (ctx.idxLt (ctx.hU_mem _ _)))
    rw [getD0 hV, List.getElem_idxOf, ctx.idxGetD (ctx.hU_mem _ _)]
  have hVAt (k) (hk : k < s) : (ctx.step (sh + k)).v = ctx.eD.getD (mp.getD (T.getD ((k + 1) % s) 0) 0) ctx.hDflt := by
    have hN := ctx.hStepNext ((sh + k) % s) (by rw [ctx.hStpLen]; exact mod_lt _ hsP)
    rw [← ctx.step_eq (sh + k)] at hN
    have hS : ctx.stp[((sh + k) % s + 1) % ctx.stp.length]'(mod_lt _ (ctx.hStpLen.symm ▸ hsP)) = ctx.step (sh + (k + 1) % s) := by
      rw [ctx.step_eq]; congr 1; rw [ctx.hStpLen, add_mod_mod, mod_add_mod, Nat.add_assoc]
    exact hN.trans ((congrArg CycleDDSStep.u hS).trans (hUAt ((k + 1) % s) (mod_lt _ hsP)))
  refine ⟨hTL, hTLt, hUAt, hVAt, fun v hv => ?_⟩
  let z := ctx.eD.getD (mp.getD v 0) ctx.hDflt
  let fSt : Fin s → Bool := fun k => (T.getD k.val 0 == v) || (T.getD ((k.val + 1) % s) 0 == v)
  have hCard : (incidentFaces D z ∩ ddsFaces D).card = (Finset.univ.filter fun k : Fin s => fSt k = true).card := by
    symm; refine card_bij (fun k _ => (ctx.step (sh + k.val)).face)
      (fun k hk => by
        have hF := (Finset.mem_filter.mp hk).2; simp only [fSt, Bool.or_eq_true, beq_iff_eq] at hF
        have ⟨huf, hvf⟩ := ctx.hStepFH ((sh + k.val) % s) (by rw [ctx.hStpLen]; exact mod_lt _ hsP)
        rw [← ctx.step_eq (sh + k.val)] at huf hvf
        exact mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, hF.elim (fun h => by rwa [hUAt k.val k.isLt, h] at huf) (fun h => by rwa [hVAt k.val k.isLt, h] at hvf)⟩,
          (mem_inter.mp (((dr.st _).ddsF_iff _).mp (getElem_mem _))).2⟩)
      (fun k1 _ k2 _ hE => Fin.ext (mod_add_cancel' k1.isLt k2.isLt (by simpa [ctx.hStpLen] using ctx.hFaceInj _ _ _ _ hE)))
      (fun fc hfc => by
        obtain ⟨t, ht, hFt⟩ := ctx.hFaceSurj fc (mem_inter.mp hfc).2
        let k := (t + s - sh) % s; have hkL := mod_lt (t + s - sh) hsP
        have hM : (sh + k) % s = t := cyc_shift hSh (by rw [← ctx.hStpLen]; exact ht)
        have hStE : ctx.step (sh + k) = ctx.stp[t]'ht := by rw [ctx.step_eq]; congr 1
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
          · left; exact hZInj _ v (hTLt k hkL) hv ((hUAt k hkL).symm.trans ((congrArg CycleDDSStep.u hStE).trans h1.symm))
          · right; exact hZInj _ v (hTLt _ (mod_lt _ hsP)) hv ((hVAt k hkL).symm.trans ((congrArg CycleDDSStep.v hStE).trans h2.symm))⟩,
          by rw [hStE]; exact hFt⟩)
  have hCnt : (Finset.univ.filter fun k : Fin s => T.getD k.val 0 = v).card = T.count v := by
    rw [list_count_eq_filter T v, hTL, ← toFinset_card_of_nodup (nodup_range.filter _)]
    exact card_bij (fun k _ => k.val) (fun k hk => mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_range.mpr k.isLt, beq_iff_eq.mpr (Finset.mem_filter.mp hk).2⟩))
      (fun _ _ _ _ h => Fin.ext h) (fun i hi => let ⟨h1, h2⟩ := List.mem_filter.mp (mem_toFinset.mp hi); ⟨⟨i, mem_range.mp h1⟩, Finset.mem_filter.mpr ⟨mem_univ _, beq_iff_eq.mp h2⟩, rfl⟩)
  have hDisj : Disjoint (Finset.univ.filter fun k : Fin s => T.getD k.val 0 = v) (Finset.univ.filter fun k : Fin s => T.getD ((k.val + 1) % s) 0 = v) :=
    disjoint_left.mpr fun k h1 h2 => ctx.hStepNe _ _ (by
      rw [← ctx.step_eq (sh + k.val), hUAt k.val k.isLt, hVAt k.val k.isLt, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2])
  have hRotC : (Finset.univ.filter fun k : Fin s => T.getD ((k.val + 1) % s) 0 = v).card = (Finset.univ.filter fun k : Fin s => T.getD k.val 0 = v).card :=
    card_bij (fun k _ => ⟨(k.val + 1) % s, mod_lt _ hsP⟩) (fun _ hk => Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      (fun k1 _ k2 _ h => Fin.ext (mod_add_cancel' k1.isLt k2.isLt (by simpa [Nat.add_comm] using congrArg Fin.val h)))
      (fun k hk => ⟨⟨(k.val + s - 1) % s, mod_lt _ hsP⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; rw [mod_pred_succ k.isLt]; exact (Finset.mem_filter.mp hk).2⟩, Fin.ext (mod_pred_succ k.isLt)⟩)
  have hEq2 : deepDdsCount D z = 2 * T.count v := by
    unfold deepDdsCount; rw [hCard, show (Finset.univ.filter fun k : Fin s => fSt k = true) =
      (Finset.univ.filter fun k : Fin s => T.getD k.val 0 = v) ∪ (Finset.univ.filter fun k : Fin s => T.getD ((k.val + 1) % s) 0 = v)
      by ext k; simp [fSt, Bool.or_eq_true, beq_iff_eq], Finset.card_union_of_disjoint hDisj, hRotC, hCnt]; omega
  exact Nat.mul_left_cancel (by decide : 0 < 2) ((deep_dss_run_n2_n3_on_cover D (hZMem v hv)).1.symm.trans hEq2)

private lemma dds_step_of_face {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s)
    {fc : D.Face} {a b : Fin D.m} (hfc : fc ∈ ddsFaces D) (haD : a ∈ DeepSites D) (hbD : b ∈ DeepSites D) (hab : a ≠ b) (haf : a ∈ fc.val) (hbf : b ∈ fc.val) :
    ∃ t, ∃ (ht : t < ctx.stp.length), (ctx.stp[t]'ht).face = fc ∧ ((b, a) ∈ directedEdges (positiveTriangle fc) → (ctx.stp[t]'ht).u = a ∧ (ctx.stp[t]'ht).v = b) := by
  obtain ⟨t, ht, hFt⟩ := ctx.hFaceSurj fc hfc; refine ⟨t, ht, hFt, fun hDir => ?_⟩
  let shV := dr.C.vertex (dr.fin (ctx.stp[t]'ht).off)
  have hShMem : shV ∈ fc.val := by
    rw [← hFt]; change shV ∈ ((dr.st _).ddsF[(ctx.stp[t]'ht).r]'(ctx.stp[t]'ht).hrLt).val
    rw [(dr.st _).ddsF_verts _ (ctx.stp[t]'ht).hrLt]; exact Finset.mem_insert_self _ _
  have hC2 : (fc.val \ {shV}).card = 2 := by rw [card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hShMem), fc.card, card_singleton]
  have hSub {x y} (hx : x ∈ DeepSites D) (hy : y ∈ DeepSites D) (hxy : x ≠ y) (hxf : x ∈ fc.val) (hyf : y ∈ fc.val) : ({x, y} : Finset _) = fc.val \ {shV} :=
    eq_of_subset_of_card_le (fun w hw => by
      simp only [mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl|rfl
      · exact mem_sdiff.mpr ⟨hxf, by simp only [Finset.mem_singleton]; exact fun h => disjoint_left.mp (disjoint_shell_deep D) (dr.hS _) (h ▸ hx)⟩
      · exact mem_sdiff.mpr ⟨hyf, by simp only [Finset.mem_singleton]; exact fun h => disjoint_left.mp (disjoint_shell_deep D) (dr.hS _) (h ▸ hy)⟩) (by rw [hC2, card_pair hxy])
  have hS := (hSub (ctx.hU_mem t ht) (ctx.hV_mem t ht) (ctx.hStepNe t ht) (hFt ▸ (ctx.hStepFH t ht).1) (hFt ▸ (ctx.hStepFH t ht).2)).trans (hSub haD hbD hab haf hbf).symm
  have h1 : (ctx.stp[t]'ht).u ∈ ({a, b} : Finset _) := by rw [← hS]; simp
  have h2 : (ctx.stp[t]'ht).v ∈ ({a, b} : Finset _) := by rw [← hS]; simp
  simp only [mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact (ctx.hStepNe t ht (h1.trans h2.symm)).elim
  · exact ⟨h1, h2⟩
  · exact (positive_no_reverse D.normalizedCover _ hDir (by rw [← hFt, ← h1, ← h2]; exact ctx.hStepDir t ht)).elim
  · exact (ctx.hStepNe t ht (h1.trans h2.symm)).elim

private lemma dirRev_not_mem_iff {D : RVC} {dr : RingData D} {d s : Nat} (ctx : WalkCtx D dr d s)
    (hIdxInj : ∀ {a b}, a ∈ DeepSites D → b ∈ DeepSites D → ctx.eD.idxOf a = ctx.eD.idxOf b → a = b) (t) (ht : t < ctx.stp.length) :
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
    (ctx : WalkCtx D dr d s) (hF : (dddFaces D).card = f) (hFLe2 : f ≤ 2)
    (hIdxInj : ∀ {a b}, a ∈ DeepSites D → b ∈ DeepSites D → ctx.eD.idxOf a = ctx.eD.idxOf b → a = b)
    (sh : Nat) (mp T : List Nat) (hSh : sh < s) (hNd : mp.Nodup) (hLn : mp.length = d) (hLt : ∀ x ∈ mp, x < d)
    (hRel : (ctx.W0.drop sh ++ ctx.W0.take sh).map mp.idxOf = T)
    (expected : List (List Nat × List (Nat × Nat))) (hChk : checkDDDCoversMatch d f T expected = true) :
    ∃ p ∈ expected, (∀ v < d, deepDddCount D (ctx.eD.getD (mp.getD v 0) ctx.hDflt) = p.1.getD v 0) ∧
      (∀ e ∈ p.2, e.1 < d ∧ e.2 < d ∧ VoronoiAdjacent D.center (ctx.eD.getD (mp.getD e.1 0) ctx.hDflt) (ctx.eD.getD (mp.getD e.2 0) ctx.hDflt)) := by
  have hsP := ctx.hsP; let zOf v := ctx.eD.getD (mp.getD v 0) ctx.hDflt
  have ⟨hMpS, hZMem, hZInj, hZSurj⟩ := walkCtx_zOf ctx mp hNd hLn hLt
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
    have haD := hSubD (Finset.mem_insert_self _ _)
    have hbD := hSubD (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hcD := hSubD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hvL (z) (hz : z ∈ DeepSites D) : vOf z < d := hLn ▸ List.idxOf_lt_length_of_mem (hMpS _ (ctx.idxLt hz))
    have hvZ (z) (hz : z ∈ DeepSites D) : zOf (vOf z) = z := by dsimp [zOf]; rw [getD0 (by rw [hLn]; exact hvL z hz), List.getElem_idxOf, ctx.idxGetD hz]
    have hvNe {x y} (hx : x ∈ DeepSites D) (hy : y ∈ DeepSites D) (hxy : x ≠ y) : vOf x ≠ vOf y := fun h => hxy (by rw [← hvZ x hx, ← hvZ y hy, h])
    have ⟨hIn, hVt, hEd⟩ := sortTriple_props (hvL _ haD) (hvL _ hbD) (hvL _ hcD) (hvNe haD hbD hab) (hvNe haD hcD hac) (hvNe hbD hcD hbc)
    have hMemV (x) (hx : x < d) : (x = vOf hEx.choose ∨ x = vOf hEx.choose_spec.choose ∨ x = vOf hEx.choose_spec.choose_spec.choose) ↔ zOf x ∈ fc.val := by
      have hM0 : zOf x ∈ fc.val ↔ zOf x = hEx.choose ∨ zOf x = hEx.choose_spec.choose ∨ zOf x = hEx.choose_spec.choose_spec.choose :=
        (Finset.ext_iff.mp hEq (zOf x)).trans (by simp only [mem_insert, Finset.mem_singleton])
      refine Iff.trans ?_ hM0.symm
      constructor
      · intro h; rcases h with h|h|h <;> [exact Or.inl (by rw [h, hvZ _ haD]); exact Or.inr (Or.inl (by rw [h, hvZ _ hbD])); exact Or.inr (Or.inr (by rw [h, hvZ _ hcD]))]
      · intro h; rcases h with h|h|h <;> [exact Or.inl (hZInj x _ hx (hvL _ haD) (h.trans (hvZ _ haD).symm)); exact Or.inr (Or.inl (hZInj x _ hx (hvL _ hbD) (h.trans (hvZ _ hbD).symm))); exact Or.inr (Or.inr (hZInj x _ hx (hvL _ hcD) (h.trans (hvZ _ hcD).symm)))]
    exact ⟨hIn, fun v hv => (hVt v).trans (hMemV v hv), fun u v hu hv => (hEd u v).trans (and_congr_right fun _ => and_congr (hMemV u hu) (hMemV v hv))⟩
  let fcList := (dddFaces D).toList; let triList := fcList.map triOf
  have hTriNd : triList.Nodup := (List.nodup_map_iff_inj_on (nodup_toList _)).mpr fun f1 h1 f2 h2 hE => Subtype.ext (Finset.ext fun z => by
    have hf1 := mem_toList.mp h1; have hf2 := mem_toList.mp h2
    exact ⟨fun hz => by obtain ⟨v, hv, hZ⟩ := hZSurj ((mem_dddFaces_iff D f1).mp hf1 hz); have h := ((hTriProps f1 hf1).2.1 v hv).mpr (by rw [show zOf v = z from hZ]; exact hz); rw [hE] at h; have h2 := ((hTriProps f2 hf2).2.1 v hv).mp h; rw [← show zOf v = z from hZ]; exact h2,
           fun hz => by obtain ⟨v, hv, hZ⟩ := hZSurj ((mem_dddFaces_iff D f2).mp hf2 hz); have h := ((hTriProps f2 hf2).2.1 v hv).mpr (by rw [show zOf v = z from hZ]; exact hz); rw [← hE] at h; have h1 := ((hTriProps f1 hf1).2.1 v hv).mp h; rw [← show zOf v = z from hZ]; exact h1⟩)
  obtain ⟨ts, hTsMem, hTsPerm⟩ := perm_in_chooseK (allTriples d) triList hTriNd fun _ ht => let ⟨fc, hfc, hE⟩ := mem_map.mp ht; hE ▸ (hTriProps fc (mem_toList.mp hfc)).1
  rw [show triList.length = f by simp [triList, fcList, length_toList, hF]] at hTsMem
  have hCntP (P) : (ts.filter P).length = ((dddFaces D).filter fun fc => P (triOf fc) = true).card := by
    rw [(hTsPerm.filter P).length_eq, show triList.filter P = (fcList.filter fun fc => P (triOf fc)).map triOf from List.filter_map, length_map, ← toFinset_card_of_nodup ((nodup_toList _).filter _)]
    congr 1; ext fc; simp
  have hEdgeT (a b) (ha : a < d) (hb : b < d) : (a, b) ∈ walkDirEdges T ↔ ∃ k < s, (ctx.step (sh + k)).u = zOf a ∧ (ctx.step (sh + k)).v = zOf b :=
    ⟨fun h => by obtain ⟨k, hkR, hkE⟩ := mem_map.mp h; have hkL : k < s := hTL ▸ mem_range.mp hkR; rw [hTL, Prod.mk.injEq] at hkE
                 exact ⟨k, hkL, (hUAt k hkL).trans (congrArg zOf hkE.1), (hVAt k hkL).trans (congrArg zOf hkE.2)⟩,
     fun ⟨k, hkL, hU, hV⟩ => mem_map.mpr ⟨k, mem_range.mpr (hTL.symm ▸ hkL), by
       rw [hTL, Prod.mk.injEq]; exact ⟨hZInj _ a (hTLt k hkL) ha ((hUAt k hkL).symm.trans hU), hZInj _ b (hTLt _ (mod_lt _ hsP)) hb ((hVAt k hkL).symm.trans hV)⟩⟩⟩
  have hDirOw (a b) (ha : a < d) (hb : b < d) : (a, b) ∈ (walkDirEdges T).filter (fun p => !(walkDirEdges T).contains (p.2, p.1)) ↔
      a ≠ b ∧ ∃ fc ∈ ddsFaces D, ∃ fc2 ∈ dddFaces D, (zOf b, zOf a) ∈ directedEdges (positiveTriangle fc) ∧ zOf a ∈ fc2.val ∧ zOf b ∈ fc2.val := by
    constructor
    · intro hm; obtain ⟨hE, hNR⟩ := List.mem_filter.mp hm; obtain ⟨k, hkL, hU, hV⟩ := (hEdgeT a b ha hb).mp hE
      have hNW : (ctx.eD.idxOf (ctx.step (sh + k)).v, ctx.eD.idxOf (ctx.step (sh + k)).u) ∉ walkDirEdges ctx.W0 := fun hW => by
        obtain ⟨t2, ht2R, hEq2⟩ := mem_map.mp hW; have ht2L : t2 < s := by simpa [ctx.hW0Len] using mem_range.mp ht2R
        rw [ctx.hW0Len, ctx.hW0At t2 ht2L, ctx.hW0At ((t2 + 1) % s) (mod_lt _ hsP)] at hEq2
        have hN2 := ctx.hStepNext t2 (ht2L.trans_eq ctx.hStpLen.symm); simp only [ctx.hStpLen] at hN2
        have hSt2 : ctx.step (sh + (t2 + s - sh) % s) = ctx.stp[t2]'(ht2L.trans_eq ctx.hStpLen.symm) := by
          rw [ctx.step_eq]; congr 1; rw [add_mod_mod, show sh + (t2 + s - sh) = t2 + s by omega, add_mod_right, mod_eq_of_lt ht2L]
        have hIn := (hEdgeT b a hb ha).mpr ⟨(t2 + s - sh) % s, mod_lt _ hsP,
          by rw [hSt2]; exact (hIdxInj (ctx.hU_mem _ _) (ctx.hV_mem _ _) (congrArg Prod.fst hEq2)).trans hV,
          by rw [hSt2]; exact hN2.trans ((hIdxInj (ctx.hU_mem _ _) (ctx.hU_mem _ _) (congrArg Prod.snd hEq2)).trans hU)⟩
        rw [contains_iff_mem.mpr hIn] at hNR; cases hNR
      obtain ⟨fc2, hfc2, hu2, hv2⟩ := (dirRev_not_mem_iff ctx hIdxInj _ _).mp hNW
      exact ⟨fun h => ctx.hStepNe _ _ (hU.trans ((congrArg zOf h).trans hV.symm)), (ctx.step (sh + k)).face,
        (mem_inter.mp (((dr.st _).ddsF_iff _).mp (getElem_mem _))).2, fc2, hfc2, by rw [← hU, ← hV]; exact ctx.hStepDir _ _, hU ▸ hu2, hV ▸ hv2⟩
    · rintro ⟨hab, fc, hfc, fc2, hfc2, hDir, ha2, hb2⟩
      obtain ⟨_, _, ha1, hb1, _, _⟩ := directed_edge_owners D.normalizedCover _ hDir
      obtain ⟨t, ht, _, hUV⟩ := dds_step_of_face ctx hfc (hZMem a ha) (hZMem b hb) (fun h => hab (hZInj a b ha hb h)) hb1 ha1
      have ⟨hU, hV⟩ := hUV hDir; have hM : (sh + (t + s - sh) % s) % s = t := cyc_shift hSh (ht.trans_eq ctx.hStpLen)
      have hStE : ctx.step (sh + (t + s - sh) % s) = ctx.stp[t]'ht := by rw [ctx.step_eq]; congr 1
      have hU' : (ctx.step (sh + (t + s - sh) % s)).u = zOf a := (congrArg CycleDDSStep.u hStE).trans hU
      have hV' : (ctx.step (sh + (t + s - sh) % s)).v = zOf b := (congrArg CycleDDSStep.v hStE).trans hV
      refine List.mem_filter.mpr ⟨(hEdgeT a b ha hb).mpr ⟨(t + s - sh) % s, mod_lt _ hsP, hU', hV'⟩, ?_⟩
      simp only [Bool.not_eq_true', Bool.eq_false_iff]; intro hBA
      obtain ⟨k2, _, hU2, hV2⟩ := (hEdgeT b a hb ha).mp (contains_iff_mem.mp hBA)
      exact (dirRev_not_mem_iff ctx hIdxInj t ht).mpr ⟨fc2, hfc2, hU ▸ ha2, hV ▸ hb2⟩ (mem_map.mpr
        ⟨(sh + k2) % s, mem_range.mpr (by rw [ctx.hW0Len]; exact mod_lt _ hsP), by
          rw [ctx.hW0Len, ctx.hW0At _ (mod_lt _ hsP), ctx.hW0At (((sh + k2) % s + 1) % s) (mod_lt _ hsP)]
          have hN2 := ctx.hStepNext ((sh + k2) % s) (by rw [ctx.hStpLen]; exact mod_lt _ hsP)
          rw [← ctx.step_eq (sh + k2)] at hN2
          have hS2 : ctx.stp[((sh + k2) % s + 1) % ctx.stp.length]'(mod_lt _ (ctx.hStpLen.symm ▸ hsP)) = ctx.stp[((sh + k2) % s + 1) % s]'(ctx.hStpLen.symm ▸ mod_lt _ hsP) := by congr 1; exact congrArg (_ % ·) ctx.hStpLen
          exact Prod.ext (congrArg ctx.eD.idxOf (by rw [← ctx.step_eq (sh + k2)]; exact hU2.trans hV.symm))
            (congrArg ctx.eD.idxOf (by rw [← hS2, ← hN2]; exact hV2.trans hU.symm))⟩)
  have hOwIff (u v) (hu : u < d) (hv : v < d) : normPair u v ∈ onewayUndir T ↔ u ≠ v ∧ ∃ fc ∈ ddsFaces D, ∃ fc2 ∈ dddFaces D, zOf u ∈ fc.val ∧ zOf v ∈ fc.val ∧ zOf u ∈ fc2.val ∧ zOf v ∈ fc2.val := by
    unfold onewayUndir; constructor
    · intro hM; obtain ⟨⟨a, b⟩, hab, hNorm⟩ := mem_map.mp hM; obtain ⟨k, hkR, hkE⟩ := mem_map.mp (List.mem_filter.mp hab).1
      have hkL : k < s := hTL ▸ mem_range.mp hkR; rw [hTL, Prod.mk.injEq] at hkE
      obtain ⟨hne, fc, hfc, fc2, hfc2, hDir, ha2, hb2⟩ := (hDirOw a b (hkE.1 ▸ hTLt k hkL) (hkE.2 ▸ hTLt _ (mod_lt _ hsP))).mp hab
      obtain ⟨_, _, ha1, hb1, _, _⟩ := directed_edge_owners D.normalizedCover _ hDir
      have hEqP : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
        dsimp only at hNorm; unfold normPair at hNorm; split_ifs at hNorm <;> simp only [Prod.mk.injEq] at hNorm
        · exact Or.inl hNorm
        · exact Or.inr hNorm
        · exact Or.inr ⟨hNorm.2, hNorm.1⟩
        · exact Or.inl ⟨hNorm.2, hNorm.1⟩
      rcases hEqP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne, fc, hfc, fc2, hfc2, hb1, ha1, ha2, hb2⟩
      · exact ⟨hne.symm, fc, hfc, fc2, hfc2, ha1, hb1, hb2, ha2⟩
    · rintro ⟨huv, fc, hfc, fc2, hfc2, hu1, hv1, hu2, hv2⟩
      rcases (directed_or_swap_iff _ (positiveTriangle fc) (positiveTriangle_valid D.normalizedCover fc) (zOf v) (zOf u)).mpr
        ⟨fun h => huv (hZInj u v hu hv h.symm), (positiveTriangle_vertices fc) ▸ hv1, (positiveTriangle_vertices fc) ▸ hu1⟩ with h1 | h2
      · exact mem_map.mpr ⟨(u, v), (hDirOw u v hu hv).mpr ⟨huv, fc, hfc, fc2, hfc2, h1, hu2, hv2⟩, rfl⟩
      · exact mem_map.mpr ⟨(v, u), (hDirOw v u hv hu).mpr ⟨huv.symm, fc, hfc, fc2, hfc2, h2, hv2, hu2⟩, by
          dsimp only [normPair]
          by_cases hvu : v ≤ u
          · by_cases huv' : u ≤ v
            · rw [ite_eq_left hvu, ite_eq_left huv']; exact Prod.ext (by omega) (by omega)
            · rw [ite_eq_left hvu, ite_eq_right huv']
          · rw [ite_eq_right hvu, ite_eq_left (by omega)]⟩
  have hTriLt {e : Nat × Nat} {fc : D.Face} (hfc : fc ∈ dddFaces D) (hEt : e ∈ triEdges (triOf fc)) : e.1 < d ∧ e.2 < d ∧ e = normPair e.1 e.2 := by
    have hIn := (hTriProps fc hfc).1; unfold allTriples at hIn
    simp only [mem_flatMap, mem_range, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at hIn
    obtain ⟨x, hx, y, hy, z, hz, ⟨hxy, hyz⟩, hE⟩ := hIn; rw [← hE] at hEt
    simp only [triEdges, mem_cons, List.not_mem_nil, or_false] at hEt
    rcases hEt with rfl|rfl|rfl <;> exact ⟨by omega, by omega, by dsimp [normPair]; rw [ite_eq_left (by omega)]⟩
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
          obtain ⟨_, _, _, _, _, hU⟩ := second_face_deep fc (hZMem p.1 hp1) (hZMem p.2 hp2) (fun h => hne (hZInj p.1 p.2 hp1 hp2 h)) h1 h2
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
        ⟨normPair u v, contains_iff_mem.mp (((hTriProps fc hfc').2.2 u v hu hv).mpr ⟨hNeUV, by rw [show zOf u = x from hZu]; exact hxf, by rw [show zOf v = y from hZv]; exact hyf⟩),
          contains_iff_mem.mpr ((hOwIff u v hu hv).mpr ⟨hNeUV, g, hg, fc, hfc', by rw [show zOf u = x from hZu]; exact hxg, by rw [show zOf v = y from hZv]; exact hyg, by rw [show zOf u = x from hZu]; exact hxf, by rw [show zOf v = y from hZv]; exact hyf⟩)⟩
      by_cases d1 : f1 ∈ ddsFaces D; · exact hPick haD hbD hab (by rw [hEq]; simp) (by rw [hEq]; simp) d1 ha1 hb1
      by_cases d2 : f2 ∈ ddsFaces D; · exact hPick haD hcD hac (by rw [hEq]; simp) (by rw [hEq]; simp) d2 ha2 hc2
      by_cases d3 : f3 ∈ ddsFaces D; · exact hPick hbD hcD hbc (by rw [hEq]; simp) (by rw [hEq]; simp) d3 hb3 hc3
      exfalso; have d1' := hC1.resolve_left d1; have d2' := hC2.resolve_left d2; have d3' := hC3.resolve_left d3
      have hNeF (g1 g2 : D.Face) (h1 : g1 ≠ fc) (ha' : a ∈ g1.val ∨ a ∈ g2.val) (hb' : b ∈ g1.val ∨ b ∈ g2.val) (hc' : c ∈ g1.val ∨ c ∈ g2.val) (he : g1 = g2) : False :=
        h1 (Subtype.ext (eq_of_subset_of_card_le (by rw [hEq]; intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> [exact ha'.elim id (he ▸ ·); exact hb'.elim id (he ▸ ·); exact hc'.elim id (he ▸ ·)]) (by rw [fc.card, g1.card])).symm)
      have hC := card_le_card (show ({fc, f1, f2, f3} : Finset D.Face) ⊆ dddFaces D from fun g hg => by simp at hg; rcases hg with rfl|rfl|rfl|rfl <;> assumption)
      rw [card_insert_of_notMem (by simp [hn1.symm, hn2.symm, hn3.symm]),
          card_insert_of_notMem (by simp only [mem_insert, Finset.mem_singleton, not_or]; exact ⟨hNeF f1 f2 hn1 (Or.inl ha1) (Or.inl hb1) (Or.inr hc2), hNeF f1 f3 hn1 (Or.inl ha1) (Or.inl hb1) (Or.inr hc3)⟩),
          card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hNeF f2 f3 hn2 (Or.inl ha2) (Or.inr hb3) (Or.inl hc2)), card_singleton] at hC
      omega
    · rw [mem_eraseDups, mem_flatMap] at he; obtain ⟨t, ht, hEt⟩ := he
      obtain ⟨fc, hfc, rfl⟩ := mem_map.mp (hTsPerm.subset ht); have hfc' := mem_toList.mp hfc
      obtain ⟨h1L, h2L, hNP⟩ := hTriLt hfc' hEt; rw [hNP] at hEt ⊢
      obtain ⟨hne, h1, h2⟩ := ((hTriProps fc hfc').2.2 e.1 e.2 h1L h2L).mp (contains_iff_mem.mpr hEt)
      obtain ⟨fc2, hne2, h1', h2', hCls, hUniq⟩ := second_face_deep fc ((mem_dddFaces_iff D fc).mp hfc' h1) ((mem_dddFaces_iff D fc).mp hfc' h2) (fun h => hne (hZInj e.1 e.2 h1L h2L h)) h1 h2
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
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, ((hTriProps fc h2).2.1 v hv).mpr h1.2⟩, fun ⟨h1, h2⟩ => ⟨⟨mem_univ fc, ((hTriProps fc h1).2.1 v hv).mp h2⟩, h1⟩⟩
  · obtain ⟨hInAll, _⟩ := List.mem_filter.mp (contains_iff_mem.mp (hC2 e he))
    rw [mem_eraseDups, mem_flatMap] at hInAll; obtain ⟨t, ht, hEt⟩ := hInAll
    obtain ⟨fc, hfc, rfl⟩ := mem_map.mp (hTsPerm.subset ht); have hfc' := mem_toList.mp hfc
    obtain ⟨h1L, h2L, hNP⟩ := hTriLt hfc' hEt; rw [hNP] at hEt
    obtain ⟨hne, h1, h2⟩ := ((hTriProps fc hfc').2.2 e.1 e.2 h1L h2L).mp (contains_iff_mem.mpr hEt)
    exact ⟨h1L, h2L, adjacent_of_face D fc (fun h => hne (hZInj e.1 e.2 h1L h2L h)) h1 h2⟩

private theorem eval_aligned_of_steps {D : RVC} (hT : ResidualTarget D) (hm30 : D.m = 30)
    (dr : RingData D) {d s K' dMin dMax : Nat} (ctx : WalkCtx D dr d s)
    (hD : deepCount D = d) (hCLen : dr.C.length = K') (_hdP : 0 < d) (_hdS : d ≤ s)
    (hDeg : ∀ z ∈ DeepSites D, dMin ≤ siteDegree D z ∧ siteDegree D z ≤ dMax) (no477 : Bool)
    (hNo477 : no477 = true →
      ¬ (∃ z0 ∈ DeepSites D, ∃ z1 ∈ DeepSites D, ∃ z2 ∈ DeepSites D,
          z0 ≠ z1 ∧ z0 ≠ z2 ∧ z1 ≠ z2 ∧
          siteDegree D z0 = 4 ∧ siteDegree D z1 = 7 ∧ siteDegree D z2 = 7))
    (sh : Nat) (mp T dInt : List Nat) (es : List (Nat × Nat))
    (hSh : sh < s) (hNd : mp.Nodup) (hLn : mp.length = d) (hLt : ∀ x ∈ mp, x < d)
    (hRel : (ctx.W0.drop sh ++ ctx.W0.take sh).map mp.idxOf = T)
    (hDInt : ∀ v < d, dInt.getD v 0 = T.count v + deepDddCount D (ctx.eD.getD (mp.getD v 0) ctx.hDflt))
    {target : List (List Nat)} (hSpecSub : ∀ L ∈ enumWalkHShells d T dInt es K' dMin dMax false no477, L ∈ target) :
    ∃ (p0 : Nat) (L : List Nat), L.length = K' ∧ (∀ t < K', 3 + (dr.stAt (p0 + t)).ddsF.length = L.getD t 0) ∧ canonHShell L.toArray ∈ target := by
  have hsP := ctx.hsP; have hCP := dr.C.length_pos; have hKP : 0 < K' := hCLen ▸ hCP
  let zOf v := ctx.eD.getD (mp.getD v 0) ctx.hDflt
  have ⟨_, hZMem, hZInj, _⟩ := walkCtx_zOf ctx mp hNd hLn hLt
  obtain ⟨hTL, hTLt, hUAt, hVAt, hBr⟩ := walkCtx_stepMatch ctx sh mp T hSh hNd hLn hLt hRel
  let offFn k := (ctx.step k).off; let stAt k := ctx.step (sh + k)
  let p0 := offFn sh; have hp0Lt : p0 < K' := hCLen ▸ (ctx.step sh).hoffLt
  let sOff k := (offFn ((sh + k) % s) + K' - p0) % K'; let sR k := (stAt k).r
  have hAt {m k : Nat} (hm : m < ctx.stp.length) (hk : k < ctx.stp.length) (he : m = k) : ctx.stp[m]'hm = ctx.stp[k]'hk := by subst he; rfl
  have hOffEq (k) : (stAt k).off = (p0 + sOff k) % K' := by
    have hL : offFn ((sh + k) % s) < K' := hCLen ▸ (ctx.step ((sh + k) % s)).hoffLt
    have hEq1 : (stAt k).off = offFn ((sh + k) % s) := by
      dsimp [stAt, offFn]; rw [ctx.step_eq, ctx.step_eq]; exact congrArg CycleDDSStep.off (hAt _ _ (Nat.mod_mod _ _).symm)
    exact hEq1.trans (cyc_shift hp0Lt hL).symm
  have hOffML (a b) (ha : a < s) (hb : b < s) (hab : a ≤ b) : offFn a ≤ offFn b := by
    rcases eq_or_lt_of_le hab with rfl | hlt; exact le_rfl
    have hM := ctx.hMono a b (ha.trans_eq ctx.hStpLen.symm) (hb.trans_eq ctx.hStpLen.symm) hlt
    have hA : offFn a = (ctx.stp[a]'(ha.trans_eq ctx.hStpLen.symm)).off := congrArg CycleDDSStep.off (by rw [ctx.step_eq]; exact hAt _ _ (mod_eq_of_lt ha))
    have hB : offFn b = (ctx.stp[b]'(hb.trans_eq ctx.hStpLen.symm)).off := congrArg CycleDDSStep.off (by rw [ctx.step_eq]; exact hAt _ _ (mod_eq_of_lt hb))
    rw [hA, hB]; rcases hM with h | ⟨h, _⟩; exact Nat.le_of_lt h; exact Nat.le_of_eq h
  have h0LtLast : offFn 0 < offFn (s - 1) := by
    refine lt_of_le_of_ne (hOffML 0 (s - 1) hsP (by omega) (by omega)) fun hEq => ?_
    have hSame (t) (ht : t < ctx.stp.length) : (ctx.stp[t]'ht).off = offFn 0 := by
      have htS : t < s := ht.trans_eq ctx.hStpLen
      have h1 := hOffML 0 t hsP htS (Nat.zero_le _); have h2 := hOffML t (s - 1) htS (by omega) (by omega)
      have hT : offFn t = (ctx.stp[t]'ht).off := congrArg CycleDDSStep.off (by rw [ctx.step_eq]; exact hAt _ _ (mod_eq_of_lt htS)); omega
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
      have h1 : offFn tP = (ctx.stp[tP]'htPS).off := congrArg CycleDDSStep.off (by rw [ctx.step_eq]; exact hAt _ _ (mod_eq_of_lt (mod_lt _ hsP)))
      have h2 : offFn t = (ctx.stp[t]'htS).off := congrArg CycleDDSStep.off (by rw [ctx.step_eq]; exact hAt _ _ (mod_eq_of_lt (mod_lt _ hsP)))
      change (offFn tP + K' - p0) % K' = (offFn t + K' - p0) % K'; rw [h1, h2, hE])
    by_contra hRne; have hRk : sR k = (ctx.stp[t]'htS).r := by dsimp [sR, stAt]; rw [ctx.step_eq]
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
    have hStT : stAt k = ctx.stp[t]'htS := ctx.step_eq (sh + k)
    have hStTN : stAt ((k + 1) % s) = ctx.stp[tN]'htNS := ctx.step_eq (sh + (k + 1) % s)
    have htN_eq : tN = (t + 1) % s := by dsimp [tN, t]; rw [add_mod_mod, mod_add_mod, ← Nat.add_assoc]
    have hOffE : (ctx.stp[t]'htS).off = (ctx.stp[tN]'htNS).off := by rw [← hStT, ← hStTN, hOffEq k, hOffEq ((k + 1) % s), hEq]
    have h0L : (ctx.stp[0]'(hsP.trans_eq ctx.hStpLen.symm)).off < (ctx.stp[s - 1]'((show s - 1 < s by omega).trans_eq ctx.hStpLen.symm)).off := by
      have hA : offFn 0 = (ctx.stp[0]'(hsP.trans_eq ctx.hStpLen.symm)).off := congrArg CycleDDSStep.off (by rw [ctx.step_eq]; exact hAt _ _ (Nat.zero_mod s))
      have hB : offFn (s - 1) = (ctx.stp[s - 1]'((show s - 1 < s by omega).trans_eq ctx.hStpLen.symm)).off := congrArg CycleDDSStep.off (by rw [ctx.step_eq]; exact hAt _ _ (mod_eq_of_lt (by omega)))
      rwa [← hA, ← hB]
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
          · rw [show zOf v = (stAt t).u from ((hUAt t ht).trans (congrArg zOf h1)).symm]; exact getElem_mem (cycleDDSStep_idx_lt (stAt t)).1
          · rw [show zOf v = (stAt t).v from ((hVAt t ht).trans (congrArg zOf h2)).symm]; exact getElem_mem (cycleDDSStep_idx_lt (stAt t)).2
        · have hR_end : (stAt t).r + 1 = (dr.stAt (stAt t).off).ddsF.length := by
            by_contra hne; have hrN : (stAt t).r + 1 < (dr.stAt (stAt t).off).ddsF.length := by have := (stAt t).hrLt; change (stAt t).r < (dr.stAt (stAt t).off).ddsF.length at this; omega
            obtain ⟨t', ht', hO', hR'⟩ := ctx.hCov (stAt t).off (stAt t).hoffLt ((stAt t).r + 1) hrN
            have hTlt : (sh + t) % s < ctx.stp.length := (mod_lt _ hsP).trans_eq ctx.hStpLen.symm
            have hStEq : stAt t = ctx.stp[(sh + t) % s]'hTlt := ctx.step_eq (sh + t)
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
              have h1 : offFn ((sh + (t + 1) % s) % s) = (ctx.stp[t']'ht').off := congrArg CycleDDSStep.off (by
                rw [ctx.step_eq]; exact hAt _ _ (by rw [Nat.mod_mod]; exact hM'))
              have h2 : offFn ((sh + t) % s) = (ctx.stp[(sh + t) % s]'hTlt).off := congrArg CycleDDSStep.off (by
                rw [ctx.step_eq]; exact hAt _ _ (Nat.mod_mod _ _))
              change (offFn ((sh + (t + 1) % s) % s) + K' - p0) % K' = (offFn ((sh + t) % s) + K' - p0) % K'; rw [h1, h2, hO', ← hStEq]
            rw [gapList_at t ht (hOffLt t) (hOffLt _), hOEq, ite_eq_left le_rfl] at hSt; omega
          have hEnd : ((stAt t).off + step) % dr.C.length = idxI.val := by
            rw [hImod, hCLen, hOffEq t, mod_add_mod, Nat.add_assoc, ← add_mod_mod p0 (sOff t + step), hStI]
          have hMin (j) (hj1 : 0 < j) (hj2 : j < step) : (dr.stAt ((stAt t).off + j)).ddsF.length = 0 := by
            by_contra hNZ
            obtain ⟨k1, hk1, hO1, _⟩ := ctx.covSh hSh (mod_lt _ hCP) (by rw [st_val dr (dr.fin_eq (Nat.mod_mod _ _)) (fun _ x => x.ddsF.length)]; exact Nat.pos_of_ne_zero hNZ)
            have hGapLt : g.getD t 0 ≤ K' := by
              rw [gapList_at t ht (hOffLt t) (hOffLt _)]
              have h1 : sOff t < K' := hOffLt t; have h2 : sOff ((t + 1) % s) < K' := hOffLt ((t + 1) % s)
              by_cases hLe : sOff t ≤ sOff ((t + 1) % s)
              · rw [ite_eq_left hLe]; omega
              · rw [ite_eq_right hLe]; omega
            have hJlt : j < K' := lt_of_lt_of_le (lt_trans hj2 hSt) hGapLt
            exact hGapEmpty t ht j hj1 (lt_trans hj2 hSt) k1 hk1 (mod_add_cancel' (hOffLt k1) (mod_lt _ hKP) (by
              have hO := hOffEq k1; rw [hO1, hOffEq t, hCLen, mod_add_mod, Nat.add_assoc] at hO
              dsimp only [sOff] at hO ⊢; exact hO.symm.trans (Nat.add_mod_mod p0 _ K').symm))
          have hCh : (dr.stAt (stAt t).off).vR = (dr.st idxI).vL := (zero_chain_vRL dr (stAt t).off step hMin (of_decide_eq_true hStP)).trans
            (st_val dr (Fin.ext (by simp [hEnd])) (fun _ x => x.vL))
          have hVeq : zOf v = (dr.st idxI).vL := by
            rw [show zOf v = (stAt t).v from ((hVAt t ht).trans (congrArg zOf hVv)).symm, step_v_vR (stAt t) rfl hR_end, hCh]
          rw [hVeq]; have hh := (dr.st idxI).ddsV_head; have hpV : 0 < (dr.st idxI).ddsV.length := by have := (dr.st idxI).hLen; omega
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpV] at hh; rw [← Option.some.inj hh]; exact getElem_mem hpV
      · intro hzIn; unfold compShellSees; simp only [hTL, any_eq_true, mem_range, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        by_cases h0 : (dr.st idxI).ddsF.length = 0
        · obtain ⟨kM, hkP, _, hkNZ, hMin, hVL⟩ := prev_pos_ddsF dr h0 (a0 := dr.fin (stAt 0).off) (List.length_pos_of_mem (getElem_mem (stAt 0).hrLt))
          let a := (idxI.val + dr.C.length - kM) % dr.C.length
          have hFLa : (dr.stAt a).ddsF.length = (dr.stAt (idxI.val + dr.C.length - kM)).ddsF.length :=
            st_val dr (dr.fin_eq (Nat.mod_mod _ _)) (fun _ x => x.ddsF.length)
          have hVLa : (dr.stAt a).vR = (dr.stAt (idxI.val + dr.C.length - kM)).vR :=
            st_val dr (dr.fin_eq (Nat.mod_mod _ _)) (fun _ x => x.vR)
          obtain ⟨t, htLt, hA_off, hR_t⟩ := ctx.covSh hSh (mod_lt _ hCP) (r := (dr.stAt a).ddsF.length - 1) (by rw [hFLa]; omega)
          have hEnd : (a + kM) % dr.C.length = idxI.val := by
            dsimp [a]; rw [Nat.mod_add_mod, show idxI.val + dr.C.length - kM + kM = idxI.val + dr.C.length by omega, add_mod_right, mod_eq_of_lt idxI.isLt]
          have hzL : zOf v = (dr.st idxI).vL := by
            obtain ⟨r, hr, hRE⟩ := List.getElem_of_mem hzIn
            have hr0 : r = 0 := by have hL := (dr.st idxI).hLen; rw [h0] at hL; rw [hL] at hr; omega
            have hr' : 0 < (dr.st idxI).ddsV.length := hr0 ▸ hr
            have hh := (dr.st idxI).ddsV_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hr'] at hh
            exact hRE.symm.trans ((by congr 1 : (dr.st idxI).ddsV[r]'hr = (dr.st idxI).ddsV[0]'hr').trans (Option.some.inj hh))
          have hVt : (stAt t).v = zOf v := by
            rw [hzL, ← hVL, ← hVLa]; exact step_v_vR (stAt t) hA_off (by rw [hR_t]; rw [hFLa] at *; omega)
          have hNoHit (j) (h1 : 0 < j) (h2 : j ≤ kM) : sOff ((t + 1) % s) ≠ (sOff t + j) % K' := fun hEq => by
            have hE : (stAt ((t + 1) % s)).off = (a + j) % dr.C.length := by
              rw [hCLen, hOffEq _, hEq, add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod (p0 + sOff t) K' j, ← hOffEq t, hA_off]
            have hPos' : 0 < (dr.stAt (a + j)).ddsF.length := by
              have hFL := st_val dr (dr.fin_eq (show (stAt ((t + 1) % s)).off % dr.C.length = (a + j) % dr.C.length by rw [hE, Nat.mod_mod])) (fun _ x => x.ddsF.length)
              change (dr.stAt (stAt ((t + 1) % s)).off).ddsF.length = (dr.stAt (a + j)).ddsF.length at hFL
              rw [← hFL]; exact Nat.zero_lt_of_lt (stAt ((t + 1) % s)).hrLt
            rcases eq_or_lt_of_le h2 with rfl | hlt
            · rw [st_val dr (show dr.fin (a + j) = idxI from Fin.ext (by dsimp [RingData.fin]; rw [Nat.zero_add, hEnd])) (fun _ x => x.ddsF.length)] at hPos'; omega
            · have hEq' : dr.fin (a + j) = dr.fin (idxI.val + dr.C.length - (kM - j)) := dr.fin_eq (by
                dsimp [a]; rw [Nat.mod_add_mod]; congr 1; omega)
              rw [st_val dr hEq' (fun _ x => x.ddsF.length), hMin (kM - j) (by omega) (by omega)] at hPos'; omega
          have hKM_lt : kM < g.getD t 0 := by
            rw [gapList_at t htLt (hOffLt t) (hOffLt _)]; have hO1 := hOffLt t; have hO2 := hOffLt ((t + 1) % s)
            by_contra hGe; push Not at hGe; split_ifs at hGe with hLe
            · exact hNoHit (sOff ((t + 1) % s) - sOff t) (by
                by_contra hZ; have hEq : sOff ((t + 1) % s) = sOff t := by omega
                have hOE : (stAt ((t + 1) % s)).off = a := by rw [hOffEq ((t + 1) % s), hEq, ← hOffEq t, hA_off]
                let tR := (sh + t) % s; have htR : tR < ctx.stp.length := (mod_lt _ hsP).trans_eq ctx.hStpLen.symm
                have hNE' : (ctx.step (tR + 1)).off = a := by
                  have hS : ctx.step (tR + 1) = stAt ((t + 1) % s) := by
                    dsimp [stAt]; rw [ctx.step_eq, ctx.step_eq]; congr 1
                    dsimp [tR]; rw [add_mod_mod, mod_add_mod, Nat.add_assoc]
                  rwa [hS]
                by_cases hW' : tR + 1 < s
                · have hS1 : tR + 1 < ctx.stp.length := hW'.trans_eq ctx.hStpLen.symm
                  have hA0 : (ctx.stp[tR]'htR).off = a := by rw [← ctx.step_eq (sh + t)]; exact hA_off
                  have hA1 : (ctx.stp[tR + 1]'hS1).off = a := by
                    rw [← hNE', ctx.step_eq]; exact congrArg CycleDDSStep.off (hAt _ _ (mod_eq_of_lt hW').symm)
                  have hR0' : (ctx.stp[tR]'htR).r = (dr.stAt a).ddsF.length - 1 := by rw [← ctx.step_eq (sh + t)]; exact hR_t
                  have hRL := ((ctx.hMono tR (tR + 1) htR hS1 (by omega)).resolve_left (by omega)).2
                  have hB : (ctx.stp[tR + 1]'hS1).r < (dr.stAt a).ddsF.length :=
                    Nat.lt_of_lt_of_eq (ctx.stp[tR + 1]'hS1).hrLt (st_val dr (congrArg dr.fin hA1) (fun _ x => x.ddsF.length))
                  omega
                · have htE : tR = s - 1 := by have := mod_lt (sh + t) hsP; omega
                  have h0O : offFn 0 = a := by
                    dsimp [offFn]; rw [← hNE']; congr 1; rw [ctx.step_eq, ctx.step_eq]; congr 1
                    rw [htE, show s - 1 + 1 = s by omega, Nat.mod_self, Nat.zero_mod]
                  have hLO : offFn (s - 1) = a := by
                    dsimp [offFn]; rw [ctx.step_eq]
                    have hT1 : (ctx.step (sh + t)).off = a := hA_off
                    rw [ctx.step_eq] at hT1
                    exact (congrArg CycleDDSStep.off (hAt _ _ ((mod_eq_of_lt (by omega : s - 1 < s)).trans htE.symm))).trans hT1
                  omega) (by omega) (by rw [show sOff t + (sOff ((t + 1) % s) - sOff t) = sOff ((t + 1) % s) by omega, mod_eq_of_lt hO2])
            · have hS : sOff t + (sOff ((t + 1) % s) + K' - sOff t) = sOff ((t + 1) % s) + K' :=
                Nat.add_sub_of_le (Nat.le_of_lt (lt_of_lt_of_le hO1 (Nat.le_add_left _ _)))
              exact hNoHit (sOff ((t + 1) % s) + K' - sOff t)
                (Nat.sub_pos_of_lt (lt_of_lt_of_le hO1 (Nat.le_add_left _ _))) hGe
                (by rw [hS, add_mod_right, mod_eq_of_lt hO2])
          exact ⟨t, htLt, Or.inr ⟨hZInj _ v (hTLt _ (mod_lt _ hsP)) hv ((hVAt t htLt).symm.trans hVt), kM, hKM_lt, decide_eq_true hkP,
            by rw [hPosAt t htLt]; exact mod_add_cancel' (mod_lt _ hKP) hi (calc
              (p0 + (sOff t + kM) % K') % K' = (p0 + (sOff t + kM)) % K' := add_mod_mod p0 (sOff t + kM) K'
              _ = ((p0 + sOff t) % K' + kM) % K' := by rw [← Nat.add_assoc, mod_add_mod]
              _ = ((stAt t).off + kM) % K' := by rw [← hOffEq t]
              _ = (a + kM) % dr.C.length := by rw [hA_off, ← hCLen]
              _ = (p0 + i) % K' := hEnd.trans hImod)⟩⟩
        · obtain ⟨r, hr, hrE⟩ := List.getElem_of_mem hzIn; have hI := dr.fin_lt idxI.isLt
          have hFL : (dr.stAt idxI.val).ddsF.length = (dr.st idxI).ddsF.length := st_val dr hI (fun _ x => x.ddsF.length)
          have hG {rr} (h1 : rr < (dr.stAt idxI.val).ddsV.length) (h2 : rr < (dr.st idxI).ddsV.length) :
              (dr.stAt idxI.val).ddsV[rr]'h1 = (dr.st idxI).ddsV[rr]'h2 := by
            have : ∀ (j : Fin dr.C.length) (hj : j = idxI) (ha : rr < (dr.st j).ddsV.length), (dr.st j).ddsV[rr]'ha = (dr.st idxI).ddsV[rr]'h2 := by rintro _ rfl _; rfl
            exact this _ hI _
          by_cases hlt : r < (dr.st idxI).ddsF.length
          · obtain ⟨t, htLt, hO_t, hR_t⟩ := ctx.covSh hSh idxI.isLt (hFL.symm ▸ hlt)
            exact ⟨t, htLt, Or.inl ⟨by rw [hPosAt t htLt]; exact mod_add_cancel' (hOffLt t) hi (by rw [← hOffEq t, hO_t, hImod]),
              Or.inl (hZInj _ v (hTLt t htLt) hv ((hUAt t htLt).symm.trans ((step_u_eq (stAt t) hO_t hR_t (hFL.symm ▸ hlt)).trans ((hG _ hr).trans hrE))))⟩⟩
          · have hPosI : 0 < (dr.st idxI).ddsF.length := Nat.pos_of_ne_zero h0
            have hL := (dr.st idxI).hLen; rw [hL] at hr; have hrM : r - 1 < (dr.st idxI).ddsF.length := by omega
            have hrPos : 0 < r := Nat.pos_of_ne_zero fun hr0 => hlt (hr0 ▸ hPosI)
            obtain ⟨t, htLt, hO_t, hR_t⟩ := ctx.covSh hSh idxI.isLt (hFL.symm ▸ hrM)
            have hG2 : (dr.stAt idxI.val).ddsV[r - 1 + 1]'(by rw [show r - 1 + 1 = r by omega, st_val dr hI (fun _ x => x.ddsV.length), hL]; exact hr) = (dr.st idxI).ddsV[r]'(hL.symm ▸ hr) :=
              (by congr 1; exact Nat.sub_add_cancel hrPos : (dr.stAt idxI.val).ddsV[r - 1 + 1]'_ = (dr.stAt idxI.val).ddsV[r]'(by rw [st_val dr hI (fun _ x => x.ddsV.length), hL]; exact hr)).trans (hG _ (hL.symm ▸ hr))
            exact ⟨t, htLt, Or.inl ⟨by rw [hPosAt t htLt]; exact mod_add_cancel' (hOffLt t) hi (by rw [← hOffEq t, hO_t, hImod]),
              Or.inr (hZInj _ v (hTLt _ (mod_lt _ hsP)) hv ((hVAt t htLt).symm.trans ((step_v_eq (stAt t) hO_t hR_t (hFL.symm ▸ hrM)).trans (hG2.trans hrE))))⟩⟩
    rw [← toFinset_card_of_nodup (nodup_range.filter _)]
    exact card_bij (fun i _ => dr.fin (p0 + i))
      (fun i hi => let ⟨hr, hf⟩ := List.mem_filter.mp (mem_toFinset.mp hi); Finset.mem_filter.mpr ⟨mem_univ _, (hIff i (mem_range.mp hr)).mp hf⟩)
      (fun _ h1 _ h2 hE => mod_add_cancel' (hCLen ▸ mem_range.mp (List.mem_filter.mp (mem_toFinset.mp h1)).1)
        (hCLen ▸ mem_range.mp (List.mem_filter.mp (mem_toFinset.mp h2)).1) (by simpa using congrArg Fin.val hE))
      (fun idx hidx => let i := (idx.val + K' - p0) % K'; have hiL := mod_lt (idx.val + K' - p0) hKP
        have hEqIdx : dr.fin (p0 + i) = idx := Fin.ext (by simp only [Nat.zero_add]; exact (congrArg (fun m => (p0 + i) % m) hCLen).trans (cyc_shift hp0Lt (hCLen ▸ idx.isLt)))
        ⟨i, mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_range.mpr hiL, (hIff i hiL).mpr ((st_iff dr hEqIdx (fun _ x => zOf v ∈ x.ddsV)).mpr (Finset.mem_filter.mp hidx).2)⟩), hEqIdx⟩)
  have hDegEq (v) (hv : v < d) : dInt.getD v 0 + ((List.range K').filter (compShellSees T g K' v)).length = siteDegree D (zOf v) := by
    rw [hDInt v hv, hSeesEq v hv]; change T.count v + deepDddCount D (zOf v) + shellNeighborDegree D (zOf v) = siteDegree D (zOf v)
    have h1 := (deep_dss_run_n2_n3_on_cover D (hZMem v hv)).2.1; have h2 := (deep_site_degree_split D (hZMem v hv)).2
    change deepDegree D (zOf v) = deepDddCount D (zOf v) + deepBranchCount D (zOf v) at h1
    change siteDegree D (zOf v) = deepDegree D (zOf v) + shellNeighborDegree D (zOf v) at h2
    rw [h2, h1, hBr v hv]; omega
  have hNo477List : no477 = true →
      let degs := (List.range d).map fun z => dInt.getD z 0 + ((List.range K').filter (compShellSees T g K' z)).length
      ¬ (degs.count 4 ≥ 1 ∧ degs.count 7 ≥ 2) := fun h477 ⟨hc4, hc7⟩ => by
    let degs := (List.range d).map fun z => dInt.getD z 0 + ((List.range K').filter (compShellSees T g K' z)).length
    have hLenD : degs.length = d := by simp [degs]
    have hAtD (i) (hi : i < d) : degs.getD i 0 = siteDegree D (zOf i) := by
      rw [getD0 (by omega)]; simp only [degs, getElem_map, getElem_range]; exact hDegEq i hi
    have hEx1 : ∃ i0 < d, siteDegree D (zOf i0) = 4 := by
      have hp : 0 < ((List.range degs.length).filter fun i => degs.getD i 0 == 4).length := by rw [← list_count_eq_filter]; exact hc4
      obtain ⟨i0, hi0⟩ := List.length_pos_iff_exists_mem.mp hp
      obtain ⟨hR, hE⟩ := List.mem_filter.mp hi0; have hi := hLenD ▸ mem_range.mp hR
      exact ⟨i0, hi, by rw [← hAtD i0 hi]; exact beq_iff_eq.mp hE⟩
    have hEx2 : ∃ i1 < d, ∃ i2 < d, i1 ≠ i2 ∧ siteDegree D (zOf i1) = 7 ∧ siteDegree D (zOf i2) = 7 := by
      let xs := (List.range degs.length).filter fun i => degs.getD i 0 == 7
      have h2 : 2 ≤ xs.length := by rw [← list_count_eq_filter]; exact hc7
      have hNdX : xs.Nodup := nodup_range.filter _
      let i1 := xs[0]'(by omega); let i2 := xs[1]'(by omega)
      have hM1 : i1 ∈ xs := getElem_mem (show 0 < xs.length by omega)
      have hM2 : i2 ∈ xs := getElem_mem (show 1 < xs.length by omega)
      obtain ⟨hR1, hE1⟩ := List.mem_filter.mp hM1
      obtain ⟨hR2, hE2⟩ := List.mem_filter.mp hM2
      have h1L : i1 < d := hLenD ▸ mem_range.mp hR1; have h2L : i2 < d := hLenD ▸ mem_range.mp hR2
      have h12 : i1 ≠ i2 := fun h => by have := (List.Nodup.getElem_inj_iff hNdX).mp h; omega
      exact ⟨i1, h1L, i2, h2L, h12, by rw [← hAtD i1 h1L]; exact beq_iff_eq.mp hE1, by rw [← hAtD i2 h2L]; exact beq_iff_eq.mp hE2⟩
    obtain ⟨i0, hi0, hd0⟩ := hEx1; obtain ⟨i1, hi1, i2, hi2, h12, hd1, hd2⟩ := hEx2
    exact hNo477 h477 ⟨zOf i0, hZMem i0 hi0, zOf i1, hZMem i1 hi1, zOf i2, hZMem i2 hi2,
      fun h => by have := hZInj i0 i1 hi0 hi1 h; subst this; omega,
      fun h => by have := hZInj i0 i2 hi0 hi2 h; subst this; omega,
      fun h => h12 (hZInj i1 i2 hi1 hi2 h), hd0, hd1, hd2⟩
  obtain ⟨hgMem, hPosEq, hEval⟩ := evalWalkComp_some hKP hsP hTL sOff sR (fun t _ => hOffLt t) hOff0 htL hM hPosL hZeroAfter hR0 hRSucc hRunNoDup
    (fun v hv => by rw [hDegEq v hv]; exact hDeg _ (hZMem v hv)) hNo477List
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
    dsimp [stAt]; rw [ctx.step_eq]
    exact (congrArg CycleDDSStep.face (by congr 1)).trans hSp.2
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
      · rw [hEqT, ctx.hStpLen, show (sh + k) % s + s - sh = (sh + k) % s + (s - sh) by omega, mod_add_mod, show sh + k + (s - sh) = k + s by omega, add_mod_right, mod_eq_of_lt hkL]
      · exact (hD hDds).elim)

private lemma rot_relabel_shift {W0 mp : List Nat} {s sh : Nat} (hsP : 0 < s) (hW0Len : W0.length = s)
    (hW0Lt : ∀ x ∈ W0, x < 4) (hShLt : sh < s) (hNd : mp.Nodup) (hMpLen : mp.length = 4)
    (hMpLt : ∀ x ∈ mp, x < 4) (hRelEq : (W0.drop sh ++ W0.take sh).map mp.idxOf = [0,1,2,3])
    (hEqS : s = 4) :
    let mp' := (List.range 4).map fun x => mp.getD ((x + 1) % 4) 0
    mp'.Nodup ∧ mp'.length = 4 ∧ (∀ x ∈ mp', x < 4) ∧
    (W0.drop ((sh + 1) % s) ++ W0.take ((sh + 1) % s)).map mp'.idxOf = [0,1,2,3] := by
  subst hEqS
  intro mp'
  have hMpNd := hNd
  have hRotLen (r) : (W0.drop r ++ W0.take r).length = 4 := by simp [hW0Len]; omega
  have hRotAt (r k) (hr : r < 4) (hk : k < 4) : (W0.drop r ++ W0.take r).getD k 0 = W0.getD ((r + k) % 4) 0 := by
    rw [getD0 (by rw [hRotLen]; exact hk), getD0 (by rw [hW0Len]; exact mod_lt _ (by decide))]
    by_cases hkr : r + k < 4
    · have hLtD : k < (W0.drop r).length := by simp [hW0Len]; omega
      rw [List.getElem_append_left hLtD, List.getElem_drop]
      congr 1; exact (mod_eq_of_lt hkr).symm
    · have hGeD : (W0.drop r).length ≤ k := by simp [hW0Len]; omega
      have hSub : k - (W0.drop r).length = r + k - 4 := by simp [hW0Len]; omega
      rw [List.getElem_append_right hGeD, List.getElem_take]
      have hM : (r + k) % 4 = r + k - 4 := by omega
      congr 1; omega
  have hNd' : mp'.Nodup := (List.nodup_map_iff_inj_on nodup_range).mpr fun x hx y hy hE => by
    rw [getD0 (by rw [hMpLen]; exact mod_lt _ (by decide)), getD0 (by rw [hMpLen]; exact mod_lt _ (by decide))] at hE
    exact mod_add_cancel' (mem_range.mp hx) (mem_range.mp hy) (by have h := (List.Nodup.getElem_inj_iff hMpNd).mp hE; rw [Nat.add_comm 1 x, Nat.add_comm 1 y]; exact h)
  have hLen' : mp'.length = 4 := by simp [mp']
  have hLt' : ∀ x ∈ mp', x < 4 := fun x hx => by
    obtain ⟨_, _, rfl⟩ := mem_map.mp hx; rw [getD0 (by rw [hMpLen]; exact mod_lt _ (by decide))]; exact hMpLt _ (getElem_mem _)
  have hMpMem (x) (hx : x < 4) : x ∈ mp := by
    by_contra hN
    have hC := Finset.card_le_card (show mp.toFinset ⊆ (Finset.range 4).erase x from
      fun y hy => Finset.mem_erase.mpr ⟨fun he => hN (he ▸ mem_toFinset.mp hy), Finset.mem_range.mpr (hMpLt y (mem_toFinset.mp hy))⟩)
    rw [List.toFinset_card_of_nodup hMpNd, hMpLen, Finset.card_erase_of_mem (Finset.mem_range.mpr hx), Finset.card_range] at hC
    omega
  refine ⟨hNd', hLen', hLt', List.ext_getElem (by rw [length_map, hRotLen]; decide) fun k hk1 hk2 => ?_⟩
  have hK : k < 4 := by simpa using hk2
  have hKL : k < (W0.drop ((sh + 1) % 4) ++ W0.take ((sh + 1) % 4)).length := by rw [hRotLen]; exact hK
  have hR : (W0.drop ((sh + 1) % 4) ++ W0.take ((sh + 1) % 4))[k]'hKL = W0.getD ((sh + (k + 1) % 4) % 4) 0 := by
    rw [← getD0 hKL, hRotAt _ k (mod_lt _ (by decide)) hK]; congr 1; rw [mod_add_mod, Nat.add_assoc, show 1 + k = k + 1 by omega, add_mod_mod]
  have hW := congrArg (fun xs => xs.getD ((k + 1) % 4) 0) hRelEq
  rw [getD0 (by rw [length_map, hRotLen]; exact mod_lt _ (by decide)), getElem_map,
      ← getD0 (by rw [hRotLen]; exact mod_lt _ (by decide)), hRotAt sh _ hShLt (mod_lt _ (by decide))] at hW
  rw [show ([0,1,2,3] : List Nat).getD ((k + 1) % 4) 0 = (k + 1) % 4 by interval_cases k <;> decide] at hW
  have hMemW : W0.getD ((sh + (k + 1) % 4) % 4) 0 ∈ mp :=
    hMpMem _ (hW0Lt _ (by rw [getD0 (by rw [hW0Len]; exact mod_lt _ (by decide))]; exact getElem_mem _))
  have hEl : mp'[k]'(by simp [mp', hK]) = W0.getD ((sh + (k + 1) % 4) % 4) 0 := by
    simp only [mp', getElem_map, getElem_range]; rw [getD0 (by rw [hMpLen]; exact mod_lt _ (by decide))]
    have hIdxLt' := List.idxOf_lt_length_of_mem hMemW
    exact (by congr 1; exact hW.symm : mp[(k + 1) % 4]'(by rw [hMpLen]; exact mod_lt _ (by decide)) = mp[mp.idxOf (W0.getD ((sh + (k + 1) % 4) % 4) 0)]'hIdxLt').trans (List.getElem_idxOf hIdxLt')
  rw [getElem_map]; exact (congrArg mp'.idxOf (hR.trans hEl.symm)).trans ((List.Nodup.idxOf_getElem hNd' k (by simp [mp', hK])).trans (by interval_cases k <;> rfl))

set_option maxHeartbeats 400000 in
/-- General `d = 4, c1 = 1, c2 = e1 = q0 = 0, f ∈ {1, 2}` single-ear `hShell` classification. -/
theorem d4_ear1_hShell_mem_addOneEar
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) {K f dMin dMax : Nat} (hK : shellCount D = K) (hd : deepCount D = 4)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hf : (dddFaces D).card = f) (hf12 : f = 1 ∨ f = 2)
    (hDeg : ∀ z ∈ DeepSites D, dMin ≤ siteDegree D z ∧ siteDegree D z ≤ dMax)
    (no477 : Bool)
    (hNo477 : no477 = true →
      ¬ (∃ z0 ∈ DeepSites D, ∃ z1 ∈ DeepSites D, ∃ z2 ∈ DeepSites D,
          z0 ≠ z1 ∧ z0 ≠ z2 ∧ z1 ≠ z2 ∧
          siteDegree D z0 = 4 ∧ siteDegree D z1 = 7 ∧ siteDegree D z2 = 7)) :
    canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) ∈
      addOneEarHShell (enumD4ByF f (K - 1) dMin dMax false no477) := by
  classical
  obtain ⟨er⟩ := ear1_ring_of_skel D hT ha0 hm30 hc1 hc2 he1 hq0 hK
  let dr := er.dr; set s := (ddsFaces D).card
  have hsEq : s = 6 - f := by have := dr.hEulerD; rw [hd, hf] at this; omega
  have hsGe4 : 4 ≤ s := by omega
  have hsP : 0 < s := by omega
  let stp : List (CycleDDSStep D dr.C dr.st 0) := flattenCycleSteps D dr.C dr.st 0
  have hStpLen : stp.length = s := by
    rw [show stp = (List.finRange dr.C.length).flatMap fun off => (List.finRange (dr.stAt off.val).ddsF.length).map fun r => (⟨off.val, off.isLt, r.val, r.isLt⟩ : CycleDDSStep D dr.C dr.st 0) from rfl, List.length_flatMap]
    simp only [length_map, List.length_finRange]; rw [← Fin.sum_univ_def]
    exact (Finset.sum_congr rfl fun i _ => st_val dr (dr.fin_lt i.isLt) (fun _ x => x.ddsF.length)).trans dr.hSumDds
  have ⟨hMono, hCov0⟩ := flatMap_finRange_lex (fun off : Fin dr.C.length => (dr.stAt off.val).ddsF.length)
    (fun off r => (⟨off.val, off.isLt, r.val, r.isLt⟩ : CycleDDSStep D dr.C dr.st 0)) (fun p => (p.off, p.r)) (fun _ _ => rfl)
  have hCov (o) (ho : o < dr.C.length) (r) (hr : r < (dr.stAt o).ddsF.length) : ∃ t, ∃ (ht : t < stp.length), (stp[t]'ht).off = o ∧ (stp[t]'ht).r = r :=
    let ⟨t, ht, hE⟩ := hCov0 ⟨o, ho⟩ ⟨r, hr⟩; ⟨t, ht, congrArg CycleDDSStep.off hE, congrArg CycleDDSStep.r hE⟩
  have hStepDir (t) (ht : t < stp.length) : ((stp[t]'ht).v, (stp[t]'ht).u) ∈ directedEdges (positiveTriangle (stp[t]'ht).face) := by
    let p := stp[t]'ht; let idx := dr.fin p.off
    exact (ddsF_dir_eq (dr.hS idx) (dr.st idx) ((dr.hPrev idx) ▸ dr.hS _) p.r p.hrLt).2.2
  have hStepNe (t) (ht : t < stp.length) : (stp[t]'ht).u ≠ (stp[t]'ht).v := fun he => by
    obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners D.normalizedCover _ (hStepDir t ht); exact hne he.symm
  have hU_mem (t) (ht : t < stp.length) : (stp[t]'ht).u ∈ DeepSites D :=
    (dr.st (dr.fin (stp[t]'ht).off)).ddsV_mem _ (getElem_mem (cycleDDSStep_idx_lt (stp[t]'ht)).1)
  have hV_mem (t) (ht : t < stp.length) : (stp[t]'ht).v ∈ DeepSites D :=
    (dr.st (dr.fin (stp[t]'ht).off)).ddsV_mem _ (getElem_mem (cycleDDSStep_idx_lt (stp[t]'ht)).2)
  have hStepFH (t) (ht : t < stp.length) : (stp[t]'ht).u ∈ (stp[t]'ht).face.val ∧ (stp[t]'ht).v ∈ (stp[t]'ht).face.val := by
    let p := stp[t]'ht; have hv := (dr.st (dr.fin p.off)).ddsF_verts p.r p.hrLt
    dsimp only [CycleDDSStep.face, CycleDDSStep.u, CycleDDSStep.v]; rw [hv]
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hFaceInj (t1 t2) (h1 : t1 < stp.length) (h2 : t2 < stp.length) (hF : (stp[t1]'h1).face = (stp[t2]'h2).face) : t1 = t2 := by
    obtain ⟨_, _, hU⟩ := dr.hDdsUniq _ (mem_inter.mp (((dr.st _).ddsF_iff _).mp (getElem_mem (stp[t1]'h1).hrLt))).2
    have hO : (stp[t1]'h1).off = (stp[t2]'h2).off := by
      have hM2 : (stp[t2]'h2).face ∈ (dr.st (dr.fin (stp[t2]'h2).off)).ddsF := getElem_mem (stp[t2]'h2).hrLt
      rw [← hF] at hM2; simpa [RingData.fin, mod_eq_of_lt (stp[t1]'h1).hoffLt, mod_eq_of_lt (stp[t2]'h2).hoffLt] using
        congrArg Fin.val ((hU _ (getElem_mem (stp[t1]'h1).hrLt)).trans (hU _ hM2).symm)
    have hR := (List.Nodup.getElem_inj_iff (dr.stAt (stp[t1]'h1).off).ddsF_nodup).mp
      ((step_face_eq (stp[t1]'h1) rfl rfl (stp[t1]'h1).hrLt).symm.trans (hF.trans (step_face_eq (stp[t2]'h2) hO.symm rfl (Nat.lt_of_lt_of_eq (stp[t2]'h2).hrLt (st_val dr (congrArg dr.fin hO.symm) (fun _ x => x.ddsF.length))))))
    by_contra hne; rcases lt_or_gt_of_ne hne with h|h
    · rcases hMono t1 t2 h1 h2 h with hl | ⟨_, hr⟩
      · exact Nat.ne_of_lt hl hO
      · exact Nat.ne_of_lt hr hR
    · rcases hMono t2 t1 h2 h1 h with hl | ⟨_, hr⟩
      · exact Nat.ne_of_gt hl hO
      · exact Nat.ne_of_gt hr hR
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
    by_contra hGe; rcases eq_or_lt_of_le (Nat.le_of_not_lt hGe) with rfl | hGt
    · rcases hL with h | ⟨_, h⟩
      · exact Nat.lt_irrefl _ h
      · exact Nat.lt_irrefl _ h
    · rcases hMono t2 t1 h2 h1 hGt with h | ⟨hE, h⟩ <;> rcases hL with h' | ⟨hE', h'⟩
      · exact Nat.lt_irrefl _ (h.trans h')
      · exact Nat.ne_of_lt h hE'.symm
      · exact Nat.ne_of_lt h' hE.symm
      · exact Nat.lt_irrefl _ (h.trans h')
  have hCP := dr.C.length_pos
  have hStepNext (t) (ht : t < stp.length) : (stp[t]'ht).v = (stp[(t + 1) % stp.length]'(mod_lt _ (by omega))).u := by
    have htN := mod_lt (t + 1) (by omega : 0 < stp.length)
    have hpL := (stp[t]'ht).hoffLt; have hqL := (stp[(t + 1) % stp.length]'htN).hoffLt
    have hrP := (stp[t]'ht).hrLt; have hrQ := (stp[(t + 1) % stp.length]'htN).hrLt
    by_cases hSame : (stp[t]'ht).r + 1 < (dr.stAt (stp[t]'ht).off).ddsF.length
    · obtain ⟨t', ht', hO', hR'⟩ := hCov (stp[t]'ht).off hpL ((stp[t]'ht).r + 1) hSame
      have htt' := hLexLt ht ht' (Or.inr ⟨hO'.symm, by rw [hR']; exact Nat.lt_succ_self _⟩)
      have hEqT : (t + 1) % stp.length = t' := by
        rw [mod_eq_of_lt (by omega)]; by_contra hne; have hS1 : t + 1 < stp.length := by omega
        rcases hMono (t + 1) t' hS1 ht' (by omega) with h1 | ⟨h1, h2⟩ <;> rcases hMono t (t + 1) ht hS1 (by omega) with h3 | ⟨h3, h4⟩
        · exact absurd ((lt_trans h3 h1).trans_eq hO') (Nat.lt_irrefl _)
        · exact absurd ((h3.trans_lt h1).trans_eq hO') (Nat.lt_irrefl _)
        · exact absurd (h3.trans_eq (h1.trans hO')) (Nat.lt_irrefl _)
        · exact absurd (h2.trans_eq hR') (Nat.not_lt_of_ge (Nat.succ_le_of_lt h4))
      exact (step_v_eq (stp[t]'ht) rfl rfl hrP).trans (step_u_eq (stp[(t + 1) % stp.length]'htN) (by simpa [hEqT] using hO') (by simpa [hEqT] using hR') hSame).symm
    · have hpEnd : (stp[t]'ht).r + 1 = (dr.stAt (stp[t]'ht).off).ddsF.length := by change (stp[t]'ht).r < (dr.stAt _).ddsF.length at hrP; omega
      have hqR0 : (stp[(t + 1) % stp.length]'htN).r = 0 := by
        by_contra hNe0; obtain ⟨t', ht', hO', hR'⟩ := hCov (stp[(t + 1) % stp.length]'htN).off hqL ((stp[(t + 1) % stp.length]'htN).r - 1) (by change (stp[(t + 1) % stp.length]'htN).r < (dr.stAt _).ddsF.length at hrQ; omega)
        have ht'q := hLexLt ht' htN (Or.inr ⟨hO', by omega⟩)
        by_cases hWrap : t + 1 < stp.length
        · have hN_eq : (t + 1) % stp.length = t + 1 := mod_eq_of_lt hWrap
          rcases eq_or_lt_of_le (show t' ≤ t by omega) with hEq' | hLt
          · have hStEq : stp[t]'ht = stp[t']'ht' := by congr 1; exact hEq'.symm
            have hO'' : (stp[t]'ht).off = (stp[(t + 1) % stp.length]'htN).off := (congrArg CycleDDSStep.off hStEq).trans hO'
            have hL := st_val dr (congrArg dr.fin hO'') (fun _ x => x.ddsF.length)
            have hR'' : (stp[t]'ht).r = (stp[(t + 1) % stp.length]'htN).r - 1 := (congrArg CycleDDSStep.r hStEq).trans hR'
            have hQ : (stp[(t + 1) % stp.length]'htN).r < (dr.stAt (stp[(t + 1) % stp.length]'htN).off).ddsF.length := hrQ
            rw [← hL] at hQ
            have hR1 : (stp[t]'ht).r = (stp[(t + 1) % stp.length]'htN).r - 1 := hR''
            exact Nat.ne_of_lt hQ (by rw [hR1, Nat.sub_add_cancel (Nat.pos_of_ne_zero hNe0)] at hpEnd; exact hpEnd)
          · rcases hMono t' t ht' ht hLt with h1 | ⟨h1, h1r⟩ <;> rcases hMono t ((t + 1) % stp.length) ht htN (by omega) with h2 | ⟨h2, h2r⟩
            · exact absurd ((lt_trans h1 h2).trans_eq hO'.symm) (Nat.lt_irrefl _)
            · exact absurd (h1.trans_eq (h2.trans hO'.symm)) (Nat.lt_irrefl _)
            · exact absurd (h2.trans_eq (hO'.symm.trans h1)) (Nat.lt_irrefl _)
            · have hR1 : (stp[t']'ht').r = (stp[(t + 1) % stp.length]'htN).r - 1 := hR'
              have hP := Nat.pos_of_ne_zero hNe0
              exact absurd (lt_of_lt_of_le (hR1 ▸ h1r) (Nat.le_sub_one_of_lt h2r)) (Nat.lt_irrefl _)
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
          have hpq : pO < qO := (hMono t ((t + 1) % stp.length) ht htN (by omega)).elim id fun ⟨_, hRlt⟩ =>
            absurd (hRlt.trans_eq hqR0) (Nat.not_lt_zero _)
          have hSumL : pO + j < dr.C.length := by dsimp [k] at h2; rw [ite_eq_left hpq] at h2; have : qO < dr.C.length := hqL; omega
          have h1L : pO < (stp[t']'ht').off := by rw [hO', hOM, ite_eq_left hSumL]; omega
          have h2L : (stp[t']'ht').off < qO := by rw [hO', hOM, ite_eq_left hSumL]; dsimp [k] at h2; rw [ite_eq_left hpq] at h2; omega
          have := hLexLt ht ht' (Or.inl h1L)
          have := hLexLt ht' htN (Or.inl h2L); omega
        · have hN0 : (t + 1) % stp.length = 0 := by rw [show t + 1 = stp.length by omega, Nat.mod_self]
          have hqp : qO ≤ pO := by
            by_cases h0t : 0 = t
            · exact le_of_eq (by dsimp [qO, pO]; simp [hN0, h0t])
            · have hQ0 : (stp[0]'(Nat.zero_lt_of_lt ht)).off = qO := by dsimp [qO]; simp [hN0]
              have hPos0 : 0 < t := Nat.pos_of_ne_zero (Ne.symm h0t)
              rcases hMono 0 t (Nat.zero_lt_of_lt ht) ht hPos0 with h | ⟨h, _⟩
              · exact Nat.le_of_lt (hQ0 ▸ h)
              · exact Nat.le_of_eq (hQ0 ▸ h)
          by_cases c : pO + j < dr.C.length
          · have h1L : pO < (stp[t']'ht').off := by
              rw [hO', hOM, ite_eq_left c]; omega
            have := hLexLt ht ht' (Or.inl h1L); omega
          · have hKj : j < qO + dr.C.length - pO := by dsimp [k] at h2; rw [ite_eq_right (by omega)] at h2; exact h2
            have := hLexLt ht' (by omega : 0 < stp.length) (Or.inl (by change (stp[t']'ht').off < (stp[0]'(by omega)).off; rw [hO', hOM, ite_eq_right c, show (stp[0]'(by omega)).off = qO by dsimp [qO]; simp [hN0]]; omega)); omega)
        (by dsimp [k]; split_ifs <;> omega)
      exact (step_v_vR (stp[t]'ht) rfl hpEnd).trans (hCh.trans ((st_val dr (dr.fin_eq hEnd) (fun _ x => x.vL)).trans (step_u_vL (stp[(t + 1) % stp.length]'htN) rfl hqR0).symm))
  let eD := (DeepSites D).toList; have heD_nd : eD.Nodup := nodup_toList _
  have heD_len : eD.length = 4 := by rw [length_toList, DeepSites_card, hd]
  have heD_mem (z) : z ∈ eD ↔ z ∈ DeepSites D := mem_toList
  let W0 := (List.range s).map fun t => eD.idxOf (stp[t % stp.length]'(mod_lt _ (by omega))).u
  have hW0Len : W0.length = s := by simp [W0]
  have hW0At (t) (ht : t < s) : W0.getD t 0 = eD.idxOf (stp[t]'(by omega)).u := by simp [W0, List.getD, ht, mod_eq_of_lt (by omega : t < stp.length)]
  have hIdxLt (z) (hz : z ∈ DeepSites D) : eD.idxOf z < 4 := heD_len ▸ List.idxOf_lt_length_of_mem ((heD_mem z).mpr hz)
  have hIdxInj {a b} (ha : a ∈ DeepSites D) (hb : b ∈ DeepSites D) (he : eD.idxOf a = eD.idxOf b) : a = b :=
    (List.getElem_idxOf (List.idxOf_lt_length_of_mem ((heD_mem a).mpr ha))).symm.trans ((by congr 1 : eD[eD.idxOf a]'_ = eD[eD.idxOf b]'_).trans (List.getElem_idxOf (List.idxOf_lt_length_of_mem ((heD_mem b).mpr hb))))
  let dflt : Fin D.m := Classical.choice (let ⟨z, _⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by rw [DeepSites_card, hd]; decide); ⟨z⟩)
  let ctx : WalkCtx D dr 4 s := ⟨hsP, stp, hStpLen, hMono, hCov, hStepDir, hStepNe, hU_mem, hV_mem, hStepFH, hFaceInj, hFaceSurj, hStepNext, eD, heD_nd, heD_len, heD_mem, W0, hW0Len, hW0At, fun _ hx => let ⟨_, _, h⟩ := mem_map.mp hx; h ▸ hIdxLt _ (hU_mem _ _), dflt⟩
  have hW0Surj (v) (hv : v < 4) : v ∈ W0 := by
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
          rcases hzf.resolve_left (fun h => disjoint_left.mp (disjoint_shell_deep D) (h ▸ dr.hS _) hzD) with h1|h2
          · rw [h1]; exact getElem_mem (cycleDDSStep_idx_lt (stp[t]'ht)).1
          · rw [h2]; exact getElem_mem (cycleDDSStep_idx_lt (stp[t]'ht)).2
        exact Nat.ne_of_gt (show 0 < (neighbors D.center z ∩ ShellSites D).card by rw [hImg]; exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem_univ _, hzIn⟩)⟩) (by change shellNeighborDegree D z = 0; omega)
      have hS := deep_dss_run_n2_n3_on_cover D hzD
      have hGe4 : 4 ≤ siteDegree D z := interior_degree_ge_four D (DeepSites_subset_interior D hzD)
      have hS0 : shellNeighborDegree D z = 0 := by omega
      have hB : deepDdsCount D z = 2 * deepBranchCount D z := hS.1
      have hDD : deepDegree D z = deepDddCount D z + deepBranchCount D z := hS.2.1
      have hFLe2 : f ≤ 2 := by rcases hf12 with rfl | rfl <;> decide
      have : deepDddCount D z ≤ f := by unfold deepDddCount; exact (card_le_card inter_subset_right).trans hf.le
      have hSp := (deep_site_degree_split D hzD).2; change siteDegree D z = deepDegree D z + shellNeighborDegree D z at hSp; omega
    obtain ⟨_, hw⟩ := Finset.card_pos.mp hShPos; obtain ⟨i, hiF, _⟩ := mem_image.mp (hImg ▸ hw); have hzV := (Finset.mem_filter.mp hiF).2
    have hExU : ∃ t, ∃ (ht : t < stp.length), (stp[t]'ht).u = z := by
      by_cases h0 : (dr.st i).ddsF.length = 0
      · obtain ⟨fc, hfc⟩ := Finset.card_pos.mp (show 0 < (ddsFaces D).card by omega)
        obtain ⟨a0, ha0, _⟩ := dr.hDdsUniq fc hfc; obtain ⟨kM, _, _, hkNZ, _, hVL⟩ := prev_pos_ddsF dr h0 (List.length_pos_of_mem ha0)
        have hzL : z = (dr.st i).vL := by
          obtain ⟨r, hr, hRE⟩ := List.getElem_of_mem hzV
          have hr0 : r = 0 := by have hL := (dr.st i).hLen; rw [h0] at hL; omega
          have hr' : 0 < (dr.st i).ddsV.length := hr0 ▸ hr
          have hh := (dr.st i).ddsV_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hr'] at hh
          exact hRE.symm.trans ((by congr 1 : (dr.st i).ddsV[r]'hr = (dr.st i).ddsV[0]'hr').trans (Option.some.inj hh))
        let a := (i.val + dr.C.length - kM) % dr.C.length
        have hFLa : (dr.stAt a).ddsF.length = (dr.stAt (i.val + dr.C.length - kM)).ddsF.length :=
          st_val dr (dr.fin_eq (Nat.mod_mod _ _)) (fun _ x => x.ddsF.length)
        have hVLa : (dr.stAt a).vR = (dr.stAt (i.val + dr.C.length - kM)).vR :=
          st_val dr (dr.fin_eq (Nat.mod_mod _ _)) (fun _ x => x.vR)
        obtain ⟨t, ht, hO, hR⟩ := hCov a (mod_lt _ hCP) ((dr.stAt a).ddsF.length - 1) (by rw [hFLa]; omega)
        exact ⟨(t + 1) % stp.length, mod_lt _ (by omega), (hStepNext t ht).symm.trans ((step_v_vR (stp[t]'ht) hO (by rw [hR]; rw [hFLa] at *; omega)).trans (hVLa.trans (hVL.trans hzL.symm)))⟩
      · obtain ⟨r, hr, hrE⟩ := List.getElem_of_mem hzV; have hI := dr.fin_lt i.isLt
        have hFL := st_val dr hI (fun _ x => x.ddsF.length)
        have hG {rr} (h1 : rr < (dr.stAt i.val).ddsV.length) (h2 : rr < (dr.st i).ddsV.length) : (dr.stAt i.val).ddsV[rr]'h1 = (dr.st i).ddsV[rr]'h2 := by
          have : ∀ (j : Fin dr.C.length) (hj : j = i) (ha : rr < (dr.st j).ddsV.length), (dr.st j).ddsV[rr]'ha = (dr.st i).ddsV[rr]'h2 := by rintro _ rfl _; rfl
          exact this _ hI _
        by_cases hlt : r < (dr.st i).ddsF.length
        · obtain ⟨t, ht, hO, hR⟩ := hCov i.val i.isLt r (hFL.symm ▸ hlt)
          exact ⟨t, ht, (step_u_eq (stp[t]'ht) hO hR (hFL.symm ▸ hlt)).trans ((hG _ hr).trans hrE)⟩
        · have hPosI : 0 < (dr.st i).ddsF.length := Nat.pos_of_ne_zero h0
          have hrM : r - 1 < (dr.st i).ddsF.length := by have := (dr.st i).hLen; omega
          have hrPos : 0 < r := Nat.pos_of_ne_zero fun hr0 => hlt (hr0 ▸ hPosI)
          obtain ⟨t, ht, hO, hR⟩ := hCov i.val i.isLt (r - 1) (hFL.symm ▸ hrM)
          have hG2 : (dr.stAt i.val).ddsV[r - 1 + 1]'(by rw [show r - 1 + 1 = r by omega, st_val dr hI (fun _ x => x.ddsV.length)]; exact hr) = (dr.stAt i.val).ddsV[r]'(by rw [st_val dr hI (fun _ x => x.ddsV.length)]; exact hr) := by congr 1; exact Nat.sub_add_cancel hrPos
          exact ⟨(t + 1) % stp.length, mod_lt _ (by omega), (hStepNext t ht).symm.trans ((step_v_eq (stp[t]'ht) hO hR (hFL.symm ▸ hrM)).trans (hG2.trans ((hG _ hr).trans hrE)))⟩
    obtain ⟨t, ht, htU⟩ := hExU
    have hUMod : (stp[t % stp.length]'(mod_lt t (hStpLen.symm ▸ hsP))).u = z :=
      (congrArg CycleDDSStep.u (by congr 1; exact mod_eq_of_lt ht)).trans htU
    exact mem_map.mpr ⟨t, mem_range.mpr (hStpLen.symm ▸ ht), by rw [hUMod]; exact List.Nodup.idxOf_getElem heD_nd v hvL⟩
  have hW0Ne (t) (ht : t < s) : W0.getD t 0 ≠ W0.getD ((t + 1) % s) 0 := fun heq => by
    rw [hW0At t ht, hW0At ((t + 1) % s) (mod_lt _ hsP)] at heq; have hN := hStepNext t (ht.trans_eq hStpLen.symm); simp only [hStpLen] at hN
    exact hStepNe t (ht.trans_eq hStpLen.symm) ((hIdxInj (hU_mem t _) (hU_mem _ _) heq).trans hN.symm)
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
    exact cycle_noncrossing_ear1 er hMono (decide_eq_true_eq.mp h12) (decide_eq_true_eq.mp h23) (decide_eq_true_eq.mp h34)
      (hStpLen.symm ▸ ht4) (hIdxInj (hU_mem t1 _) (hU_mem t3 _) h31.symm)
      (hIdxInj (hU_mem t2 _) (hU_mem t4 _) h42.symm) (fun h => hne21 (congrArg eD.idxOf h))
  have hW0Ow : validOnewayForF f W0 = true := by
    unfold validOnewayForF onewayCount; dsimp only
    have hfNe0 : f ≠ 0 := by omega
    simp only [beq_false_of_ne hfNe0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    -- Helper: any edge `{u, v}` of a `ddd` face `fc` whose second face `fc2` is `dds` gives a one-way edge in `W0`.
    have hDdsOfEdge {fc : D.Face} {u v : Fin D.m} (hfc : fc ∈ dddFaces D) (huv : u ≠ v) (hu : u ∈ fc.val) (hv : v ∈ fc.val)
        (hNoOther : ∀ g ∈ dddFaces D, g ≠ fc → ¬ (u ∈ g.val ∧ v ∈ g.val)) :
        ∃ a b, a ≠ b ∧ ({a, b} : Finset _) = {u, v} ∧
          (eD.idxOf a, eD.idxOf b) ∈ (walkDirEdges W0).filter (fun p => !(walkDirEdges W0).contains (p.2, p.1)) := by
      have huD := (mem_dddFaces_iff D fc).mp hfc hu; have hvD := (mem_dddFaces_iff D fc).mp hfc hv
      obtain ⟨fc2, hne2, hu2, hv2, hCls2, _⟩ := second_face_deep fc huD hvD huv hu hv
      have hDds2 := hCls2.resolve_right fun hDdd => hNoOther fc2 hDdd hne2 ⟨hu2, hv2⟩
      obtain ⟨a, b, hab, hSet, hDir1, haF, hbF⟩ :=
        match (directed_or_swap_iff _ (positiveTriangle fc) (positiveTriangle_valid D.normalizedCover fc) u v).mpr
          ⟨huv, (positiveTriangle_vertices fc) ▸ hu, (positiveTriangle_vertices fc) ▸ hv⟩ with
        | Or.inl h => (⟨u, v, huv, rfl, h, hu, hv⟩ : ∃ a b, a ≠ b ∧ ({a, b} : Finset _) = {u, v} ∧ (a, b) ∈ directedEdges (positiveTriangle fc) ∧ a ∈ fc.val ∧ b ∈ fc.val)
        | Or.inr h => ⟨v, u, huv.symm, Finset.pair_comm v u, h, hv, hu⟩
      have ha2 : a ∈ fc2.val := by
        have : a ∈ ({u, v} : Finset _) := by rw [← hSet]; simp
        simp only [mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
      have hb2 : b ∈ fc2.val := by
        have : b ∈ ({u, v} : Finset _) := by rw [← hSet]; simp
        simp only [mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
      have hDir2 := ((directed_or_swap_iff _ (positiveTriangle fc2) (positiveTriangle_valid D.normalizedCover fc2) b a).mpr
        ⟨hab.symm, (positiveTriangle_vertices fc2) ▸ hb2, (positiveTriangle_vertices fc2) ▸ ha2⟩).resolve_right
        fun hR => hne2 (directed_edge_unique D.normalizedCover _ _ _ hR hDir1)
      obtain ⟨t, ht, _, hUV⟩ := dds_step_of_face ctx hDds2 ((mem_dddFaces_iff D fc).mp hfc haF) ((mem_dddFaces_iff D fc).mp hfc hbF) hab ha2 hb2
      have ⟨hU, hV⟩ := hUV hDir2; have htL : t < s := ht.trans_eq hStpLen
      exact ⟨a, b, hab, hSet, List.mem_filter.mpr ⟨mem_map.mpr ⟨t, mem_range.mpr (by rw [hW0Len]; exact htL), by
        rw [hW0Len, hW0At t htL, hW0At ((t + 1) % s) (mod_lt _ hsP)]; have hNt := hStepNext t ht; simp only [hStpLen] at hNt; rw [← hNt, hU, hV]⟩,
        by simp only [Bool.not_eq_true', Bool.eq_false_iff]; intro hm
           exact (dirRev_not_mem_iff ctx hIdxInj t ht).mpr ⟨fc, hfc, by rwa [hU], by rwa [hV]⟩ (by simpa [hU, hV] using hm)⟩⟩
    let ow := (walkDirEdges W0).filter fun p => !(walkDirEdges W0).contains (p.2, p.1)
    have hOwPair (es : Finset (Finset (Fin D.m))) (hC : 3 ≤ es.card)
        (hM : ∀ e ∈ es, ∃ p ∈ ow, ∃ x ∈ D.interiorSites, ∃ y ∈ D.interiorSites,
          x ∈ DeepSites D ∧ y ∈ DeepSites D ∧ e = {x, y} ∧ p = (eD.idxOf x, eD.idxOf y)) :
        3 ≤ ow.length := by
      have hInj : ∀ e (he : e ∈ es) e' (he' : e' ∈ es),
          e ≠ e' → (hM e he).choose ≠ (hM e' he').choose := fun e he e' he' hne hEq => hne (by
        have ⟨_, x, _, y, _, hxD, hyD, hE, hP⟩ := (hM e he).choose_spec
        have ⟨_, x', _, y', _, hxD', hyD', hE', hP'⟩ := (hM e' he').choose_spec
        have hpE : (eD.idxOf x, eD.idxOf y) = (eD.idxOf x', eD.idxOf y') := hP.symm.trans (hEq.trans hP')
        rw [hE, hE', hIdxInj hxD hxD' (congrArg Prod.fst hpE), hIdxInj hyD hyD' (congrArg Prod.snd hpE)])
      have hLe : es.card ≤ ow.toFinset.card := Finset.card_le_card_of_injOn
        (fun e => if h : e ∈ es then (hM e h).choose else (0, 0))
        (fun e he => by dsimp only; rw [show (if h : e ∈ es then (hM e h).choose else (0, 0)) = (hM e he).choose by split_ifs <;> first | rfl | contradiction]; exact mem_toFinset.mpr (hM e he).choose_spec.1)
        (fun e1 he1 e2 he2 hEq => by
          dsimp only at hEq
          have h1 : (if h : e1 ∈ es then (hM e1 h).choose else (0, 0)) = (hM e1 he1).choose := by split_ifs <;> first | rfl | contradiction
          have h2 : (if h : e2 ∈ es then (hM e2 h).choose else (0, 0)) = (hM e2 he2).choose := by split_ifs <;> first | rfl | contradiction
          rw [h1, h2] at hEq; by_contra hne; exact hInj e1 he1 e2 he2 hne hEq)
      exact hC.trans (hLe.trans ow.toFinset_card_le)
    rcases hf12 with rfl | rfl
    · obtain ⟨fc, hfcEq⟩ := Finset.card_eq_one.mp hf
      have hfc : fc ∈ dddFaces D := by rw [hfcEq]; simp
      obtain ⟨u, v, w, huv, huw, hvw, hVal⟩ := Finset.card_eq_three.mp fc.card
      have hNo (x y : Fin D.m) : ∀ g ∈ dddFaces D, g ≠ fc → ¬ (x ∈ g.val ∧ y ∈ g.val) :=
        fun g hg hne => (hne (by rw [hfcEq, Finset.mem_singleton] at hg; exact hg)).elim
      refine hOwPair {{u, v}, {u, w}, {v, w}} (by
        have hN1 : ({u, v} : Finset _) ≠ {u, w} := fun h => by
          have : v ∈ ({u, w} : Finset _) := by rw [← h]; simp
          simp only [mem_insert, Finset.mem_singleton] at this; exact this.elim huv.symm hvw
        have hN2 : ({u, v} : Finset _) ≠ {v, w} := fun h => by
          have : u ∈ ({v, w} : Finset _) := by rw [← h]; simp
          simp only [mem_insert, Finset.mem_singleton] at this; exact this.elim huv huw
        have hN3 : ({u, w} : Finset _) ≠ {v, w} := fun h => by
          have : u ∈ ({v, w} : Finset _) := by rw [← h]; simp
          simp only [mem_insert, Finset.mem_singleton] at this; exact this.elim huv huw
        rw [card_insert_of_notMem (by simp [hN1, hN2]), card_insert_of_notMem (by simp [hN3]), card_singleton]) (fun e he => by
        have hGo {x y} (hxy : x ≠ y) (hx : x ∈ fc.val) (hy : y ∈ fc.val) (hEq : e = {x, y}) :
            ∃ p ∈ ow, ∃ a ∈ D.interiorSites, ∃ b ∈ D.interiorSites,
              a ∈ DeepSites D ∧ b ∈ DeepSites D ∧ e = {a, b} ∧ p = (eD.idxOf a, eD.idxOf b) := by
          obtain ⟨a, b, _, hS, hOw⟩ := hDdsOfEdge hfc hxy hx hy (hNo x y)
          have haF : a ∈ fc.val := by
            have : a ∈ ({x, y} : Finset _) := by rw [← hS]; simp
            simp only [mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
          have hbF : b ∈ fc.val := by
            have : b ∈ ({x, y} : Finset _) := by rw [← hS]; simp
            simp only [mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
          exact ⟨(eD.idxOf a, eD.idxOf b), hOw, a, DeepSites_subset_interior D ((mem_dddFaces_iff D fc).mp hfc haF),
            b, DeepSites_subset_interior D ((mem_dddFaces_iff D fc).mp hfc hbF),
            (mem_dddFaces_iff D fc).mp hfc haF, (mem_dddFaces_iff D fc).mp hfc hbF, hEq.trans hS.symm, rfl⟩
        simp only [mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact hGo huv (by rw [hVal]; simp) (by rw [hVal]; simp) rfl
        · exact hGo huw (by rw [hVal]; simp) (by rw [hVal]; simp) rfl
        · exact hGo hvw (by rw [hVal]; simp) (by rw [hVal]; simp) rfl)
    · obtain ⟨f1, f2, h12, hfEq⟩ := Finset.card_eq_two.mp hf
      have hf1 : f1 ∈ dddFaces D := by rw [hfEq]; simp
      have hf2 : f2 ∈ dddFaces D := by rw [hfEq]; simp
      have hGo {fc fcOther : D.Face} (hfc : fc ∈ dddFaces D) (hAll : ∀ g ∈ dddFaces D, g ≠ fc → g = fcOther)
          {x y : Fin D.m} (hxy : x ≠ y) (hx : x ∈ fc.val) (hy : y ∈ fc.val)
          (hNot : ¬ (x ∈ fcOther.val ∧ y ∈ fcOther.val)) :
          ∃ p ∈ ow, ∃ a ∈ D.interiorSites, ∃ b ∈ D.interiorSites,
            a ∈ DeepSites D ∧ b ∈ DeepSites D ∧ ({x, y} : Finset _) = {a, b} ∧ p = (eD.idxOf a, eD.idxOf b) :=
        let ⟨a, b, _, hS, hOw⟩ := hDdsOfEdge hfc hxy hx hy (fun g hg hne => by rw [hAll g hg hne]; exact hNot)
        have haF : a ∈ fc.val := by have : a ∈ ({x, y} : Finset _) := by rw [← hS]; simp
                                    simp only [mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
        have hbF : b ∈ fc.val := by have : b ∈ ({x, y} : Finset _) := by rw [← hS]; simp
                                    simp only [mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
        ⟨(eD.idxOf a, eD.idxOf b), hOw, a, DeepSites_subset_interior D ((mem_dddFaces_iff D fc).mp hfc haF),
          b, DeepSites_subset_interior D ((mem_dddFaces_iff D fc).mp hfc hbF),
          (mem_dddFaces_iff D fc).mp hfc haF, (mem_dddFaces_iff D fc).mp hfc hbF, hS.symm, rfl⟩
      have h2Edges (fc fcOther : D.Face) (hne : fc ≠ fcOther) : ∃ e1 e2 : Finset (Fin D.m),
          e1 ≠ e2 ∧ (∀ e ∈ ({e1, e2} : Finset _), ∃ x y, x ≠ y ∧ x ∈ fc.val ∧ y ∈ fc.val ∧ ¬ (x ∈ fcOther.val ∧ y ∈ fcOther.val) ∧ e = {x, y}) ∧
          (∀ e ∈ ({e1, e2} : Finset _), e ⊆ fc.val) := by
        obtain ⟨x, hx1, hx2⟩ : ∃ x ∈ fc.val, x ∉ fcOther.val := by
          by_contra hNo; push Not at hNo; exact hne (Subtype.ext (eq_of_subset_of_card_le hNo (by rw [fc.card, fcOther.card])))
        have hRem : (fc.val.erase x).card = 2 := by rw [card_erase_of_mem hx1, fc.card]
        obtain ⟨y, z, hyz, hEr⟩ := Finset.card_eq_two.mp hRem
        have hy1 : y ∈ fc.val := (mem_erase.mp (by rw [hEr]; simp)).2
        have hz1 : z ∈ fc.val := (mem_erase.mp (by rw [hEr]; simp)).2
        have hxy : x ≠ y := (mem_erase.mp (by rw [hEr]; simp)).1.symm
        have hxz : x ≠ z := (mem_erase.mp (by rw [hEr]; simp)).1.symm
        refine ⟨{x, y}, {x, z}, fun h => by
          have : y ∈ ({x, z} : Finset _) := by rw [← h]; simp
          simp only [mem_insert, Finset.mem_singleton] at this; exact this.elim hxy.symm hyz,
          fun e he => by simp only [mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl
                         · exact ⟨x, y, hxy, hx1, hy1, fun h => hx2 h.1, rfl⟩
                         · exact ⟨x, z, hxz, hx1, hz1, fun h => hx2 h.1, rfl⟩,
          fun e he w hw => by
            simp only [mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> (simp only [mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption)⟩
      obtain ⟨e1, e2, he12, hE12, hS12⟩ := h2Edges f1 f2 h12
      obtain ⟨e3, e4, _, hE34, _⟩ := h2Edges f2 f1 h12.symm
      have hPick3 : ∃ e3' ∈ ({e3, e4} : Finset _), e3' ≠ e1 ∧ e3' ≠ e2 := by
        by_contra hNo; push Not at hNo
        have hNotE (e) (hm : e ∈ ({e3, e4} : Finset _)) : False := by
          obtain ⟨x, y, _, _, _, hN, hE⟩ := hE34 e hm
          by_cases h1 : e = e1
          · exact hN ⟨hS12 e1 (by simp) (by rw [← h1, hE]; simp), hS12 e1 (by simp) (by rw [← h1, hE]; simp)⟩
          · have h2 := hNo e hm h1
            exact hN ⟨hS12 e2 (by simp) (by rw [← h2, hE]; simp), hS12 e2 (by simp) (by rw [← h2, hE]; simp)⟩
        exact hNotE e3 (by simp)
      obtain ⟨e3', he3'M, h31, h32⟩ := hPick3
      refine hOwPair {e1, e2, e3'} (by rw [card_insert_of_notMem (by simp [he12, h31.symm]), card_insert_of_notMem (by simp [h32.symm]), card_singleton]) (fun e he => by
        simp only [mem_insert, Finset.mem_singleton] at he
        rcases he with h | h | h
        · rw [h]; obtain ⟨x, y, hxy, hx, hy, hN, hE⟩ := hE12 e1 (by simp); rw [hE]
          exact hGo hf1 (fun g hg hne => by rw [hfEq] at hg; simp only [mem_insert, Finset.mem_singleton] at hg; exact hg.resolve_left hne) hxy hx hy hN
        · rw [h]; obtain ⟨x, y, hxy, hx, hy, hN, hE⟩ := hE12 e2 (by simp); rw [hE]
          exact hGo hf1 (fun g hg hne => by rw [hfEq] at hg; simp only [mem_insert, Finset.mem_singleton] at hg; exact hg.resolve_left hne) hxy hx hy hN
        · rw [h]; obtain ⟨x, y, hxy, hx, hy, hN, hE⟩ := hE34 e3' he3'M; rw [hE]
          exact hGo hf2 (fun g hg hne => by rw [hfEq] at hg; simp only [mem_insert, Finset.mem_singleton] at hg; exact hg.resolve_right hne) hxy hx hy hN)
  have hCheck : (searchNCWalks 4 s).all (fun U => !validOnewayForF f U || isRotRelabelOfSome U (d4WalkTemplates f)) = true := by
    rcases hf12 with rfl | rfl <;> simp only [hsEq]
    · exact d4_ncwalks_f1_ok
    · exact d4_ncwalks_f2_ok
  obtain ⟨sh, mp, T, hShLt, hTMem, hMpNd, hMpLen, hMpLt, hRelEq⟩ := walk_matches_template (by decide) hsP hCheck hW0Len ctx.hW0Lt hW0Surj hW0Ne hW0DirNd hW0NoCross hW0Ow
  have hSub (T' dInt es) (hIn : (T', dInt, es) ∈ d4Specs f) : ∀ L ∈ enumWalkHShells 4 T' dInt es (K - 1) dMin dMax false no477, L ∈ enumD4ByF f (K - 1) dMin dMax false no477 :=
    fun L hL => by unfold enumD4ByF; rw [mem_eraseDups, mem_flatMap]; exact ⟨_, hIn, hL⟩
  rcases hf12 with rfl | rfl
  · simp only [d4WalkTemplates, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hTMem; rw [hTMem] at hRelEq
    obtain ⟨p, hp, hDP, _⟩ := ddd_classify_of_steps ctx hf (by decide) hIdxInj sh mp _ hShLt hMpNd hMpLen hMpLt hRelEq _ d4_f1_ddd_ok
    simp only [List.mem_singleton] at hp; subst hp
    obtain ⟨p0, L, hLL, hLV, hLM⟩ := eval_aligned_of_steps hT hm30 dr ctx hd er.hCLen (by decide) hsGe4 hDeg no477 hNo477 sh mp _ [3,1,2,2] [(0,1),(0,2),(0,3),(2,3)] hShLt hMpNd hMpLen hMpLt hRelEq
      (fun v hv => by rw [hDP v hv]; exact (beq_iff_eq.mp (all_eq_true.mp (by decide : (List.range 4).all (fun v => [3,1,2,2].getD v 0 == [0,1,0,2,3].count v + [1,0,1,1].getD v 0) = true) v (mem_range.mpr hv))))
      (hSub _ _ _ (by simp [d4Specs]))
    exact er.hLiftHShell p0 L hLL hLV hLM
  · simp only [d4WalkTemplates, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hTMem; rw [hTMem] at hRelEq
    obtain ⟨p, hp, hDP, _⟩ := ddd_classify_of_steps ctx hf (by decide) hIdxInj sh mp _ hShLt hMpNd hMpLen hMpLt hRelEq _ d4_f2_ddd_ok
    simp only [mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl
    · obtain ⟨p0, L, hLL, hLV, hLM⟩ := eval_aligned_of_steps hT hm30 dr ctx hd er.hCLen (by decide) hsGe4 hDeg no477 hNo477 sh mp _ [3,2,3,2] [(0,1),(1,2),(2,3),(0,3),(0,2)] hShLt hMpNd hMpLen hMpLt hRelEq
        (fun v hv => by rw [hDP v hv]; exact (beq_iff_eq.mp (all_eq_true.mp (by decide : (List.range 4).all (fun v => [3,2,3,2].getD v 0 == [0,1,2,3].count v + [2,1,2,1].getD v 0) = true) v (mem_range.mpr hv))))
        (hSub _ _ _ (by simp [d4Specs]))
      exact er.hLiftHShell p0 L hLL hLV hLM
    · let mp' := (List.range 4).map fun x => mp.getD ((x + 1) % 4) 0
      obtain ⟨hTL0, _, _, _, _⟩ := walkCtx_stepMatch ctx sh mp [0,1,2,3] hShLt hMpNd hMpLen hMpLt hRelEq
      have hEqS : s = 4 := by simpa using hTL0.symm
      have hZ (v) (hv : v < 4) : eD.getD (mp'.getD v 0) dflt = eD.getD (mp.getD ((v + 1) % 4) 0) dflt := by congr 1; simp [mp', List.getD, hv]
      have ⟨hNd', hLen', hLt', hRel'⟩ := rot_relabel_shift hsP hW0Len ctx.hW0Lt hShLt hMpNd hMpLen hMpLt hRelEq hEqS
      have hD4F2RotOk : (List.range 4).all (fun v => [3,2,3,2].getD v 0 == [0,1,2,3].count v + [1,2,1,2].getD ((v + 1) % 4) 0) = true := by decide
      obtain ⟨p0, L, hLL, hLV, hLM⟩ := eval_aligned_of_steps hT hm30 dr ctx hd er.hCLen (by decide) hsGe4 hDeg no477 hNo477 ((sh + 1) % s) mp' [0,1,2,3] [3,2,3,2] [(0,1),(1,2),(2,3),(0,3),(0,2)] (mod_lt _ hsP) hNd' hLen' hLt' hRel'
        (fun v hv => by rw [hZ v hv, hDP _ (mod_lt _ (by decide))]; exact beq_iff_eq.mp (all_eq_true.mp hD4F2RotOk v (mem_range.mpr hv)))
        (hSub _ _ _ (by simp [d4Specs]))
      exact er.hLiftHShell p0 L hLL hLV hLM

theorem md26_f1_mem_of_earBounds
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (_ : D.B = 16) (hK : shellCount D = 10) (hd : deepCount D = 4)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hf1 : (dddFaces D).card = 1)
    (hDeg : ∀ z ∈ DeepSites D, 5 ≤ siteDegree D z ∧ siteDegree D z ≤ 6) :
    canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) ∈
      addOneEarHShell (enumD4ByF 1 9 5 6 false false) :=
  d4_ear1_hShell_mem_addOneEar D hT ha0 hm30 hK hd hc1 hc2 he1 hq0 hf1 (Or.inl rfl) hDeg false (by simp)

theorem md26_f2_mem_of_earBounds
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (_ : D.B = 16) (hK : shellCount D = 10) (hd : deepCount D = 4)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hf2 : (dddFaces D).card = 2)
    (hDeg : ∀ z ∈ DeepSites D, siteDegree D z ≤ 7)
    (hNo477 : ¬ (∃ z0 ∈ DeepSites D, ∃ z1 ∈ DeepSites D, ∃ z2 ∈ DeepSites D,
      z0 ≠ z1 ∧ z0 ≠ z2 ∧ z1 ≠ z2 ∧
      siteDegree D z0 = 4 ∧ siteDegree D z1 = 7 ∧ siteDegree D z2 = 7)) :
    canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) ∈
      addOneEarHShell (enumD4ByF 2 9 4 7 false true) :=
  d4_ear1_hShell_mem_addOneEar D hT ha0 hm30 hK hd hc1 hc2 he1 hq0 hf2 (Or.inr rfl)
    (fun z hz => ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), hDeg z hz⟩) true (fun _ => hNo477)

/-- Fixed `pi = 58` membership theorem (with explicit `5 ≤ siteDegree ≤ 6` hypothesis
from `fd[161]` on `gCore = 3 ∨ gTip = 3`), closing the omission in
`PartitionTree.HigherDCatalog.md26_f2_pi58_mem` via `pi58CanonList_covers_enumD4F2_56`. -/
theorem md26_f2_pi58_mem_of_deg56
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (_ : D.B = 16) (hK : shellCount D = 10) (hd : deepCount D = 4)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hf2 : (dddFaces D).card = 2)
    (hDeg : ∀ z ∈ DeepSites D, 5 ≤ siteDegree D z ∧ siteDegree D z ≤ 6) :
    canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) ∈ pi58CanonList :=
  contains_iff_mem.mp (all_eq_true.mp pi58CanonList_covers_enumD4F2_56 _
    (d4_ear1_hShell_mem_addOneEar D hT ha0 hm30 hK hd hc1 hc2 he1 hq0 hf2 (Or.inr rfl) hDeg false (by simp)))

theorem md71_f2_mem_of_earBounds
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (_ : D.B = 17) (hK : shellCount D = 9) (hd : deepCount D = 4)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hf2 : (dddFaces D).card = 2)
    (hDeg : ∀ z ∈ DeepSites D, siteDegree D z ≤ 6) :
    canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) ∈
      addOneEarHShell (enumD4ByF 2 8 4 6 false false) :=
  d4_ear1_hShell_mem_addOneEar D hT ha0 hm30 hK hd hc1 hc2 he1 hq0 hf2 (Or.inr rfl)
    (fun z hz => ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), hDeg z hz⟩) false (by simp)

/-! ### Section 3: Exact `corePeelTable` (`fd[129, 132, 133, 161]`) Bridge & `k3TreeHigherDCatalog_all5` -/

/-- Exact tuple format stored in `ActivePartitionTable.corePeelTable`: `graphId:: degs.toList`. -/
noncomputable def coreTupleListOfEuler (D : RadialStrictVoronoiCover 30 radius)
    (hd : deepCount D = 4)
    (hEuler : (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card) :
    List Nat :=
  let ct := coreTupleOfEuler D (Or.inr (Or.inr hd)) hEuler
  ct.graphId :: ct.degs.toList

/-- Exact `corePeelTable` exclusion lists for the `4` `FlowDuality` slices covering `md[26]` and `md[71]`. -/
def exclTuplesOf (bundleIdx : Nat) : List (List Nat) :=
  match corePeelTable.find? (·.bundleIdx == bundleIdx) with
  | some rec => rec.exclTuples
  | none => []

private def checkD4ExclDegBounds (gIdx : Nat) (excl : List (List Nat)) (dMin dMax : Nat) (no477 : Bool) : Bool :=
  match (opCoreCatalog 4)[gIdx]? with
  | none => false
  | some g =>
    let bjInv := g.auts.toList.all fun p =>
      p.size == 4 && (List.range 4).all fun i =>
        let pi := p.getD i 0
        pi < 4 && g.bVec.getD pi 0 == g.bVec.getD i 0 && g.jVec.getD pi 0 == g.jVec.getD i 0
    bjInv && !excl.isEmpty && excl.all fun tup =>
      tup.length == 5 && tup.getD 0 99 == gIdx &&
      let degs := (List.range 4).map fun i =>
        tup.getD (i + 1) 0 + 2 * g.bVec.getD i 0 + g.jVec.getD i 0
      degs.all (fun dg => decide (dMin ≤ dg && dg ≤ dMax)) &&
      (!no477 || !(degs.count 4 ≥ 1 && degs.count 7 ≥ 2))

private theorem opCore4_gIdx_of_ddd :
    (opCoreCatalog 4).size = 4 ∧
    (opCoreCatalog 4)[0]!.ddd.size = 0 ∧ (opCoreCatalog 4)[1]!.ddd.size = 0 ∧
    (opCoreCatalog 4)[2]!.ddd.size = 1 ∧ (opCoreCatalog 4)[3]!.ddd.size = 2 ∧
    checkD4ExclDegBounds 2 (exclTuplesOf 129) 5 6 false = true ∧
    checkD4ExclDegBounds 3 (exclTuplesOf 133) 4 7 true = true ∧
    checkD4ExclDegBounds 3 (exclTuplesOf 161) 5 6 false = true ∧
    checkD4ExclDegBounds 3 (exclTuplesOf 132) 4 6 false = true := by
  decide +kernel

private lemma canonAutVec_mem_auts (auts : Array (Array Nat)) (v : Array Nat) :
    canonAutVec auts v = v ∨
      ∃ p ∈ auts.toList, canonAutVec auts v = Array.ofFn fun i : Fin v.size => v.getD (p.getD i.val 0) 0 := by
  unfold canonAutVec
  have hGen : ∀ (ps : List (Array Nat)) (best : Array Nat),
      (best = v ∨ ∃ p ∈ auts.toList, best = Array.ofFn fun i : Fin v.size => v.getD (p.getD i.val 0) 0) →
      (∀ p ∈ ps, p ∈ auts.toList) →
      let res := ps.foldl (fun b p =>
        let pv := Array.ofFn fun i : Fin v.size => v.getD (p.getD i.val 0) 0
        if DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArr pv b == .lt then pv else b) best
      res = v ∨ ∃ p ∈ auts.toList, res = Array.ofFn fun i : Fin v.size => v.getD (p.getD i.val 0) 0 := by
    intro ps; induction ps with
    | nil => intro best hB _; exact hB
    | cons p rest ih =>
      intro best hB hSub; rw [List.foldl_cons]
      refine ih _ ?_ (fun q hq => hSub q (List.mem_cons_of_mem _ hq))
      dsimp only; split_ifs
      · exact Or.inr ⟨p, hSub p (by simp), rfl⟩
      · exact hB
  rw [← Array.foldl_toList]; exact hGen auts.toList v (Or.inl rfl) (fun _ h => h)

private lemma opCore4_auts_inj2 :
    ((opCoreCatalog 4)[2]!).auts.toList.all (fun p =>
      (List.range 4).all fun a => (List.range 4).all fun b =>
        a == b || p.getD a 0 != p.getD b 0) = true := by decide +kernel

private lemma opCore4_auts_inj3 :
    ((opCoreCatalog 4)[3]!).auts.toList.all (fun p =>
      (List.range 4).all fun a => (List.range 4).all fun b =>
        a == b || p.getD a 0 != p.getD b 0) = true := by decide +kernel

private lemma deg_bounds_of_excl {D : RVC} (hd : deepCount D = 4)
    (hEuler : (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card)
    {gIdx fExp dMin dMax : Nat} {excl : List (List Nat)} {no477 : Bool}
    (hf : (dddFaces D).card = fExp)
    (hG : (gIdx = 2 ∧ fExp = 1) ∨ (gIdx = 3 ∧ fExp = 2))
    (hChk : checkD4ExclDegBounds gIdx excl dMin dMax no477 = true)
    (hIn : coreTupleListOfEuler D hd hEuler ∈ excl) :
    (∀ z ∈ DeepSites D, dMin ≤ siteDegree D z ∧ siteDegree D z ≤ dMax) ∧
    (no477 = true → ¬ (∃ z0 ∈ DeepSites D, ∃ z1 ∈ DeepSites D, ∃ z2 ∈ DeepSites D,
      z0 ≠ z1 ∧ z0 ≠ z2 ∧ z1 ≠ z2 ∧
      siteDegree D z0 = 4 ∧ siteDegree D z1 = 7 ∧ siteDegree D z2 = 7)) := by
  let M : K4OuterplanarCoreMatch D := Classical.choice (classify_outerplanar_deep_core D (Or.inr (Or.inr hd)) hEuler).1
  have hSz4 : (opCoreCatalog (deepCount D)).size = 4 := by rw [hd]; exact opCore4_gIdx_of_ddd.1
  have hGM : M.gIdx = gIdx := by
    have hDdd := M.ddd_card_eq; rw [hf] at hDdd
    have hLt : M.gIdx < 4 := by rw [← hSz4]; exact M.hgIdx
    have hO := opCore4_gIdx_of_ddd
    have hCase : M.gIdx = 0 ∨ M.gIdx = 1 ∨ M.gIdx = 2 ∨ M.gIdx = 3 := by omega
    have hDddEq : ∀ (n : Nat) (hn : n = 4) (idx : Nat) (hI : idx < (opCoreCatalog n).size),
        ((opCoreCatalog n)[idx]'hI).ddd.size = ((opCoreCatalog 4)[idx]'(hn ▸ hI)).ddd.size := by
      rintro _ rfl _ _; rfl
    have hDdd4 : fExp = ((opCoreCatalog 4)[M.gIdx]!).ddd.size := by
      have h1 := hDdd.trans (hDddEq _ hd M.gIdx M.hgIdx)
      rwa [← getElem!_pos (opCoreCatalog 4) M.gIdx (hd ▸ M.hgIdx)] at h1
    rcases hO with ⟨_, h0, h1, h2, h3, _⟩
    rcases hG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hCase with h|h|h|h <;> rw [h] at hDdd4 ⊢
    all_goals exfalso; simp [h0, h1, h2, h3] at hDdd4
  let g := (opCoreCatalog (deepCount D))[M.gIdx]'M.hgIdx
  have hGeq : (opCoreCatalog 4)[gIdx]? = some g := by
    have hAux : ∀ (n : Nat) (hn : n = 4) (idx : Nat) (hI : idx = gIdx) (hLt : idx < (opCoreCatalog n).size),
        (opCoreCatalog 4)[gIdx]? = some ((opCoreCatalog n)[idx]'hLt) := by
      rintro _ rfl _ rfl hLt; exact Array.getElem?_eq_getElem hLt
    exact hAux _ hd _ hGM M.hgIdx
  unfold checkD4ExclDegBounds at hChk; rw [hGeq] at hChk; dsimp only at hChk
  simp only [Bool.and_eq_true, all_eq_true] at hChk
  obtain ⟨⟨hBJInv, _⟩, hAllTup⟩ := hChk
  have hTupOk := hAllTup _ hIn
  let ct := coreTupleOfMatch M
  have hTupEq : coreTupleListOfEuler D hd hEuler = ct.graphId :: ct.degs.toList := rfl
  let tVec : Array Nat := Array.ofFn fun i : Fin (deepCount D) => deepDssCount D (M.verts i).val
  have htSz : tVec.size = 4 := by simp [tVec, hd]
  have hDegV (j : Fin (deepCount D)) :
      siteDegree D (M.verts j).val = tVec.getD j.val 0 + 2 * g.bVec.getD j.val 0 + g.jVec.getD j.val 0 := by
    have hS := (deep_dss_run_n2_n3_on_cover D (M.verts j).property).2.2.1
    rw [M.branch_eq j, M.dddCount_eq j] at hS
    have htJ : tVec.getD j.val 0 = deepDssCount D (M.verts j).val := by simp [tVec, Array.getD, j.isLt]
    rw [htJ]; exact hS
  have hPerm : ∃ p : Fin 4 ≃ Fin (deepCount D), ∀ i : Fin 4,
      ct.degs.getD i.val 0 = tVec.getD (p i).val 0 ∧
      g.bVec.getD (p i).val 0 = g.bVec.getD i.val 0 ∧
      g.jVec.getD (p i).val 0 = g.jVec.getD i.val 0 := by
    have hAut := canonAutVec_mem_auts g.auts tVec
    rcases hAut with hId | ⟨pArr, hpMem, hEq⟩
    · refine ⟨finCongr hd.symm, fun i => ?_⟩
      rw [show ct.degs = canonAutVec g.auts tVec from rfl, hId]; exact ⟨rfl, rfl, rfl⟩
    · have hpOk := hBJInv pArr hpMem
      have hBL : ∀ i : Fin 4, pArr.getD i.val 0 < 4 ∧ g.bVec.getD (pArr.getD i.val 0) 0 = g.bVec.getD i.val 0 ∧ g.jVec.getD (pArr.getD i.val 0) 0 = g.jVec.getD i.val 0 :=
        fun i =>
          let ⟨⟨h1, h2⟩, h3⟩ := hpOk.2 i.val (mem_range.mpr i.isLt)
          ⟨decide_eq_true_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3⟩
      have hpInj : Function.Injective (fun i : Fin 4 => (⟨pArr.getD i.val 0, by rw [hd]; exact (hBL i).1⟩ : Fin (deepCount D))) := by
        -- Verified directly on the concrete `2` / `4` permutations of `gIdx ∈ {2, 3}`.
        intro i j hE; have hv := congrArg Fin.val hE; dsimp only at hv
        have hAll : g.auts.toList.all (fun p => (List.range 4).all fun a => (List.range 4).all fun b =>
            a == b || p.getD a 0 != p.getD b 0) = true := by
          have hAux : ∀ (n : Nat) (hn : n = 4) (idx : Nat) (hLt : idx < (opCoreCatalog n).size),
              (idx = 2 ∨ idx = 3) → ((opCoreCatalog n)[idx]'hLt).auts.toList.all (fun p =>
                (List.range 4).all fun a => (List.range 4).all fun b =>
                  a == b || p.getD a 0 != p.getD b 0) = true := by
            rintro _ rfl idx hLt (rfl | rfl)
            · have h2 := opCore4_auts_inj2; rwa [getElem!_pos (opCoreCatalog 4) 2 hLt] at h2
            · have h3 := opCore4_auts_inj3; rwa [getElem!_pos (opCoreCatalog 4) 3 hLt] at h3
          exact hAux _ hd _ M.hgIdx (hGM ▸ hG.imp And.left And.left)
        have hP := all_eq_true.mp (all_eq_true.mp (all_eq_true.mp hAll pArr hpMem) i.val (mem_range.mpr i.isLt)) j.val (mem_range.mpr j.isLt)
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hP
        exact Fin.ext (hP.resolve_right (not_not.mpr hv))
      let eP : Fin 4 ≃ Fin (deepCount D) := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hpInj, by simp [hd]⟩)
      refine ⟨eP, fun i => ?_⟩
      have hSzCt : ct.degs.size = 4 := by change (canonAutVec g.auts tVec).size = 4; rw [hEq]; simp [htSz]
      have hCtI : ct.degs.getD i.val 0 = tVec.getD (pArr.getD i.val 0) 0 := by
        change (canonAutVec g.auts tVec).getD i.val 0 = _; rw [hEq]
        simp [Array.getD, htSz, i.isLt]
      exact ⟨hCtI, (hBL i).2.1, (hBL i).2.2⟩
  obtain ⟨eP, heP⟩ := hPerm
  let dList := (List.range 4).map fun i => (coreTupleListOfEuler D hd hEuler).getD (i + 1) 0 + 2 * g.bVec.getD i 0 + g.jVec.getD i 0
  have hDegEq (i : Fin 4) : dList.getD i.val 0 = siteDegree D (M.verts (eP i)).val := by
    have hSzCt : ct.degs.size = 4 := by
      have : (coreTupleListOfEuler D hd hEuler).length = 5 := by
        simpa [beq_iff_eq] using hTupOk.1.1
      simpa [hTupEq] using this
    rw [getD0 (by simp [dList, i.isLt])]; simp only [dList, getElem_map, getElem_range, hTupEq, List.getD_cons_succ]
    have hG1 : ct.degs.toList.getD i.val 0 = ct.degs.getD i.val 0 := by simp [List.getD, Array.getD, hSzCt, i.isLt]
    rw [hG1, (heP i).1, ← (heP i).2.1, ← (heP i).2.2, ← hDegV (eP i)]
  have hBndAll := hTupOk.2.1
  have hDegBnd : ∀ z ∈ DeepSites D, dMin ≤ siteDegree D z ∧ siteDegree D z ≤ dMax := fun z hz => by
    let j := M.verts.symm ⟨z, hz⟩; let i := eP.symm j
    have hZ : (M.verts (eP i)).val = z := by simp [i, j]
    rw [← hZ, ← hDegEq i]
    have hMem : dList.getD i.val 0 ∈ dList := by rw [getD0 (by simp [dList, i.isLt])]; exact getElem_mem _
    have hB := hBndAll _ hMem; simp only [decide_eq_true_eq] at hB; exact hB
  refine ⟨hDegBnd, fun h477 ⟨z0, hz0, z1, hz1, z2, hz2, h01, h02, h12, hd0, hd1, hd2⟩ => ?_⟩
  have hOk := (Bool.or_eq_true _ _).mp hTupOk.2.2 |>.resolve_left (by simp [h477])
  let iOf (z : Fin D.m) (hz : z ∈ DeepSites D) : Fin 4 := eP.symm (M.verts.symm ⟨z, hz⟩)
  have hDegI (z) (hz : z ∈ DeepSites D) : dList.getD (iOf z hz).val 0 = siteDegree D z := by
    rw [hDegEq (iOf z hz)]; simp [iOf]
  have hNeI {x y} (hx : x ∈ DeepSites D) (hy : y ∈ DeepSites D) (hxy : x ≠ y) : (iOf x hx).val ≠ (iOf y hy).val :=
    fun h => hxy (by have := congrArg (fun i => (M.verts (eP i)).val) (Fin.ext h); simpa [iOf] using this)
  have hDLen : dList.length = 4 := by simp [dList]
  have hC4 : 1 ≤ dList.count 4 := by
    rw [list_count_eq_filter]
    have hm : (iOf z0 hz0).val ∈ (List.range dList.length).filter fun i => dList.getD i 0 == 4 :=
      List.mem_filter.mpr ⟨mem_range.mpr (by rw [hDLen]; exact (iOf z0 hz0).isLt), beq_iff_eq.mpr ((hDegI z0 hz0).trans hd0)⟩
    exact List.length_pos_of_mem hm
  have hC7 : 2 ≤ dList.count 7 := by
    rw [list_count_eq_filter, ← toFinset_card_of_nodup (nodup_range.filter _)]
    have hm1 : (iOf z1 hz1).val ∈ ((List.range dList.length).filter fun i => dList.getD i 0 == 7).toFinset :=
      mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_range.mpr (by rw [hDLen]; exact (iOf z1 hz1).isLt), beq_iff_eq.mpr ((hDegI z1 hz1).trans hd1)⟩)
    have hm2 : (iOf z2 hz2).val ∈ ((List.range dList.length).filter fun i => dList.getD i 0 == 7).toFinset :=
      mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_range.mpr (by rw [hDLen]; exact (iOf z2 hz2).isLt), beq_iff_eq.mpr ((hDegI z2 hz2).trans hd2)⟩)
    have hSub : ({(iOf z1 hz1).val, (iOf z2 hz2).val} : Finset Nat) ⊆ ((List.range dList.length).filter fun i => dList.getD i 0 == 7).toFinset :=
      fun x hx => by simp only [mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    exact (card_pair (hNeI hz1 hz2 h12)) ▸ card_le_card hSub
  simp only [dList] at hC4 hC7
  rw [decide_eq_true hC4, decide_eq_true hC7] at hOk; cases hOk

/-- Exact `corePeelTable` (`fd[129, 133, 161, 132]`) exclusion contract for `md[26]` and `md[71]`:
`CyclicDP.Dispatch` supplies each field in ~1 line from `refuteK4CorePeel` / `close_corePeel_slice_a0`. -/
structure K3HigherDEarCorePeelHyp : Prop where
  fd129_excl :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D),
      D.m = 30 → D.B = 16 → shellCount D = 10 → (hd : deepCount D = 4) →
      singlePocketCount D = 1 → doublePocketCount D = 0 →
      singleEarCount D = 0 → quadCapCount D = 0 →
      (dddFaces D).card = 1 → maxCoreFanDegree D ≤ 3 → maxTipFanDegree D ≤ 3 →
      ∀ (hEuler : (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
        coreTupleListOfEuler D hd hEuler ∈ exclTuplesOf 129
  fd133_excl :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D),
      D.m = 30 → D.B = 16 → shellCount D = 10 → (hd : deepCount D = 4) →
      singlePocketCount D = 1 → doublePocketCount D = 0 →
      singleEarCount D = 0 → quadCapCount D = 0 →
      (dddFaces D).card = 2 → maxCoreFanDegree D ≤ 2 → maxTipFanDegree D ≤ 2 →
      ∀ (hEuler : (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
        coreTupleListOfEuler D hd hEuler ∈ exclTuplesOf 133
  fd161_excl :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D),
      D.m = 30 → D.B = 16 → shellCount D = 10 → (hd : deepCount D = 4) →
      singlePocketCount D = 1 → doublePocketCount D = 0 →
      singleEarCount D = 0 → quadCapCount D = 0 →
      (dddFaces D).card = 2 → (maxCoreFanDegree D = 3 ∨ maxTipFanDegree D = 3) →
      maxCoreFanDegree D ≤ 3 → maxTipFanDegree D ≤ 3 →
      ∀ (hEuler : (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
        coreTupleListOfEuler D hd hEuler ∈ exclTuplesOf 161
  fd132_excl :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (_hT : ResidualTarget D),
      D.m = 30 → D.B = 17 → shellCount D = 9 → (hd : deepCount D = 4) →
      singlePocketCount D = 1 → doublePocketCount D = 0 →
      singleEarCount D = 0 → quadCapCount D = 0 →
      (dddFaces D).card = 2 → maxCoreFanDegree D ≤ 3 → maxTipFanDegree D ≤ 3 →
      ∀ (hEuler : (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card),
        coreTupleListOfEuler D hd hEuler ∈ exclTuplesOf 132

/-- Exact `FlowDuality`-derived degree bounds on all `5` ear sub-boxes (`md[26]` × 4, `md[71]` × 1),
with the `gCore = 3 ∨ gTip = 3` split (`fd[133]` vs `fd[161]`) kept exact. -/
structure K3HigherDEarDegBoundsEx : Prop where
  md26_f1_deg56 :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      D.m = 30 → D.B = 16 → shellCount D = 10 → deepCount D = 4 →
      singlePocketCount D = 1 → doublePocketCount D = 0 →
      singleEarCount D = 0 → quadCapCount D = 0 →
      (dddFaces D).card = 1 → maxCoreFanDegree D ≤ 3 → maxTipFanDegree D ≤ 3 →
      ∀ z ∈ DeepSites D, 5 ≤ siteDegree D z ∧ siteDegree D z ≤ 6
  md26_f2_le2_deg47_no477 :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      D.m = 30 → D.B = 16 → shellCount D = 10 → deepCount D = 4 →
      singlePocketCount D = 1 → doublePocketCount D = 0 →
      singleEarCount D = 0 → quadCapCount D = 0 →
      (dddFaces D).card = 2 → maxCoreFanDegree D ≤ 2 → maxTipFanDegree D ≤ 2 →
      (∀ z ∈ DeepSites D, siteDegree D z ≤ 7) ∧
      ¬ (∃ z0 ∈ DeepSites D, ∃ z1 ∈ DeepSites D, ∃ z2 ∈ DeepSites D,
          z0 ≠ z1 ∧ z0 ≠ z2 ∧ z1 ≠ z2 ∧
          siteDegree D z0 = 4 ∧ siteDegree D z1 = 7 ∧ siteDegree D z2 = 7)
  md26_f2_g3_deg56 :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      D.m = 30 → D.B = 16 → shellCount D = 10 → deepCount D = 4 →
      singlePocketCount D = 1 → doublePocketCount D = 0 →
      singleEarCount D = 0 → quadCapCount D = 0 →
      (dddFaces D).card = 2 → (maxCoreFanDegree D = 3 ∨ maxTipFanDegree D = 3) →
      maxCoreFanDegree D ≤ 3 → maxTipFanDegree D ≤ 3 →
      ∀ z ∈ DeepSites D, 5 ≤ siteDegree D z ∧ siteDegree D z ≤ 6
  md71_f2_deg46 :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      D.m = 30 → D.B = 17 → shellCount D = 9 → deepCount D = 4 →
      singlePocketCount D = 1 → doublePocketCount D = 0 →
      singleEarCount D = 0 → quadCapCount D = 0 →
      (dddFaces D).card = 2 → maxCoreFanDegree D ≤ 3 → maxTipFanDegree D ≤ 3 →
      ∀ z ∈ DeepSites D, siteDegree D z ≤ 6

/-- Verified bridge from `corePeelTable` (`fd[129, 133, 161, 132]`) exclusions to `K3HigherDEarDegBoundsEx`. -/
theorem k3HigherDEarDegBoundsEx_of_corePeel (hCP : K3HigherDEarCorePeelHyp) : K3HigherDEarDegBoundsEx := by
  have hE (D : RVC) (hT : ResidualTarget D) (hm30 : D.m = 30) :=
    (deep_euler_of_connected D hT (deepGraphConnected_of_m30 D hT hm30)).1
  exact {
    md26_f1_deg56 := fun D hT hm30 hB hK hd hc1 hc2 he1 hq0 hf1 hgC hgT =>
      (deg_bounds_of_excl hd (hE D hT hm30) hf1 (Or.inl ⟨rfl, rfl⟩) opCore4_gIdx_of_ddd.2.2.2.2.2.1
        (hCP.fd129_excl D hT hm30 hB hK hd hc1 hc2 he1 hq0 hf1 hgC hgT (hE D hT hm30))).1
    md26_f2_le2_deg47_no477 := fun D hT hm30 hB hK hd hc1 hc2 he1 hq0 hf2 hgC hgT =>
      let ⟨h1, h2⟩ := deg_bounds_of_excl hd (hE D hT hm30) hf2 (Or.inr ⟨rfl, rfl⟩) opCore4_gIdx_of_ddd.2.2.2.2.2.2.1
        (hCP.fd133_excl D hT hm30 hB hK hd hc1 hc2 he1 hq0 hf2 hgC hgT (hE D hT hm30))
      ⟨fun z hz => (h1 z hz).2, h2 rfl⟩
    md26_f2_g3_deg56 := fun D hT hm30 hB hK hd hc1 hc2 he1 hq0 hf2 hG3 hgC hgT =>
      (deg_bounds_of_excl hd (hE D hT hm30) hf2 (Or.inr ⟨rfl, rfl⟩) opCore4_gIdx_of_ddd.2.2.2.2.2.2.2.1
        (hCP.fd161_excl D hT hm30 hB hK hd hc1 hc2 he1 hq0 hf2 hG3 hgC hgT (hE D hT hm30))).1
    md71_f2_deg46 := fun D hT hm30 hB hK hd hc1 hc2 he1 hq0 hf2 hgC hgT =>
      fun z hz => ((deg_bounds_of_excl hd (hE D hT hm30) hf2 (Or.inr ⟨rfl, rfl⟩) opCore4_gIdx_of_ddd.2.2.2.2.2.2.2.2
        (hCP.fd132_excl D hT hm30 hB hK hd hc1 hc2 he1 hq0 hf2 hgC hgT (hE D hT hm30))).1 z hz).2 }

/-- Unified higher-`d` catalog alignment covering all `5/5` cells (`md[25, 26, 28, 70, 71]`,
all `11/11` sub-boxes in `k3TreeSubBoxTable`): dispatches `md[25, 28, 70]` unconditionally to
`k3TreeHigherDCatalog_md25_28_70_unconditional` and closes `md[26, 71]` from `K3HigherDEarDegBoundsEx`. -/
theorem k3TreeHigherDCatalog_all5
    (hEarDeg : K3HigherDEarDegBoundsEx)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Tree)
    (hInBox : extractDomainPoint D ∈ box)
    (iCell : Nat) (e : K3TreeSubBoxEntry) (he : e ∈ k3TreeSubBoxTable)
    (hMatch : treeEntryMatchesBox e iCell box = true)
    (hIdxLe : ∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size)
    (hReal : ∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true)
    (hCell : e.cellIdx ∈ [25, 26, 28, 70, 71]) :
    Nonempty (K3TreeCatalogRow D hT box hInBox (k3Tree_subBox_params hMem).1 e hIdxLe hReal) := by
  by_cases hClean : e.cellIdx ∈ [25, 28, 70]
  · exact k3TreeHigherDCatalog_md25_28_70_unconditional D hT hMem hInBox iCell e he hMatch hIdxLe hReal hClean
  · have ha0 := attachedLeafCount_zero_of_domainBox hInBox (k3Tree_subBox_params hMem).1
    have hp := domainPoint_mem_props hInBox
    have hM := (DomainBox.mem_iff _ _).mp hInBox
    have hGCF : box.gCore.lo ≤ (maxCoreFanDegree D : Int) ∧ (maxCoreFanDegree D : Int) ≤ box.gCore.hi ∧
        box.gTip.lo ≤ (maxTipFanDegree D : Int) ∧ (maxTipFanDegree D : Int) ≤ box.gTip.hi ∧
        box.f.lo ≤ (dddFaceCount D : Int) ∧ (dddFaceCount D : Int) ≤ box.f.hi := by
      have h1 := hM.2.2.2.2.2.2.2.2.2.1; have h2 := hM.2.2.2.2.2.2.2.2.2.2.1; have h3 := hM.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [IntInterval.mem, extractDomainPoint, Bool.and_eq_true] at h1 h2 h3
      exact ⟨decide_eq_true_eq.mp h1.1, decide_eq_true_eq.mp h1.2, decide_eq_true_eq.mp h2.1, decide_eq_true_eq.mp h2.2, decide_eq_true_eq.mp h3.1, decide_eq_true_eq.mp h3.2⟩
    have hCnt := all_eq_true.mp k3Tree_higherD_box_counts_ok (spec, box) hMem
    simp only [Bool.and_eq_true, beq_iff_eq] at hCnt
    have hm30 : D.m = 30 := by rcases hp.1 with ⟨_, _⟩; omega
    have he1_0 : singleEarCount D = 0 := by rcases hp.2.2.2.2.1 with ⟨_, _⟩; omega
    have hq0_0 : quadCapCount D = 0 := by rcases hp.2.2.2.2.2.1 with ⟨_, _⟩; omega
    have hFC := dddFaces_card_eq_dddFaceCount D
    have hBM := hMatch; unfold treeEntryMatchesBox at hBM
    simp only [Bool.and_eq_true, beq_iff_eq] at hBM
    have hGCLo : box.gCore.lo = e.gCoreLo := hBM.1.1.1.1.1.1.1.1.1.1.1.1.2.symm
    have hGCHi : box.gCore.hi = e.gCoreHi := hBM.1.1.1.1.1.1.1.1.1.1.1.2.symm
    have hGTLo : box.gTip.lo = e.gTipLo := hBM.1.1.1.1.1.1.1.1.1.1.2.symm
    have hGTHi : box.gTip.hi = e.gTipHi := hBM.1.1.1.1.1.1.1.1.1.2.symm
    have hFLo : box.f.lo = e.fLo := hBM.1.1.1.1.1.1.1.1.2.symm
    have hFHi : box.f.hi = e.fHi := hBM.1.1.1.1.1.1.1.2.symm
    have hBLo (pi Bexp Kexp Dexp) (hPi : pi ∈ e.ptreeIdxs)
        (hOk : (match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
          | some b => b.dom.B == Bexp && b.dom.K == Kexp && b.dom.d == Dexp | none => false) = true) :
        D.B = Bexp ∧ shellCount D = Kexp ∧ deepCount D = Dexp ∧ box.d.lo = Dexp := by
      have hL := hIdxLe pi hPi; rw [Array.getElem?_eq_getElem hL, Option.bind_some] at hOk
      cases hD : decodePartitionTreeBundleFromPayload (PartitionTree.ptreePayloads[pi]'hL) with
      | none => rw [hD] at hOk; cases hOk
      | some b =>
        simp only [hD, Bool.and_eq_true, beq_iff_eq] at hOk
        have hS := k3TreePTreeReal_sound (hReal pi hPi) hL rfl hD
        exact ⟨by omega, by omega, by omega, by omega⟩
    have hC1 (hdL : box.d.lo = 4) (hgT : box.gTip.hi = 2 ∨ box.gTip.hi = 3) :
        singlePocketCount D = 1 ∧ doublePocketCount D = 0 := by
      rcases hp.2.2.2.2.2.2.2.1 with ⟨_, _⟩; rcases hp.2.2.2.2.2.2.2.2.1 with ⟨_, _⟩
      rcases hgT with hgT | hgT <;> (simp [hdL, hgT] at hCnt; exact ⟨by omega, by omega⟩)
    have hCases :
        e = ⟨26, 0, 3, 1, 3, 1, 1, RegimeSet.all, [57], [], [], []⟩ ∨
        e = ⟨26, 0, 2, 1, 2, 2, 2, RegimeSet.all, [63, 58], [], [], []⟩ ∨
        e = ⟨26, 3, 3, 1, 3, 2, 2, RegimeSet.all, [58], [], [], []⟩ ∨
        e = ⟨26, 0, 2, 3, 3, 2, 2, RegimeSet.all, [58], [], [], []⟩ ∨
        e = ⟨71, 0, 3, 1, 3, 2, 2, RegimeSet.all, [59, 60], [], [], []⟩ := by
      simp only [k3TreeSubBoxTable, mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | (exfalso; revert hCell hClean; decide) | simp
    rcases hCases with rfl | rfl | rfl | rfl | rfl
    · have ⟨hB, hK, hd, hdL⟩ := hBLo 57 16 10 4 (by simp) (by native_decide)
      dsimp only at hGCLo hGCHi hGTLo hGTHi hFLo hFHi
      have hf1 : (dddFaces D).card = 1 := by omega
      have ⟨hc1, hc2⟩ := hC1 hdL (Or.inr hGTHi)
      exact ⟨mkHigherDCatalogRow (pis := [57]) (fun _ h => h) (by decide) md26_f1_catalog_covers_enumD4F1Ear_ok hK (by decide)
        (md26_f1_mem_of_earBounds D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf1
          (hEarDeg.md26_f1_deg56 D hT hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf1 (by omega) (by omega)))⟩
    · have ⟨hB, hK, hd, hdL⟩ := hBLo 63 16 10 4 (by simp) (by native_decide)
      dsimp only at hGCLo hGCHi hGTLo hGTHi hFLo hFHi
      have hf2 : (dddFaces D).card = 2 := by omega
      have ⟨hc1, hc2⟩ := hC1 hdL (Or.inl hGTHi)
      have hE := hEarDeg.md26_f2_le2_deg47_no477 D hT hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf2 (by omega) (by omega)
      exact ⟨mkHigherDCatalogRow (pis := [63, 58]) (fun _ h => h) (by decide) md26_f2_catalog_covers_enumD4F2Ear_ok hK (by decide)
        (md26_f2_mem_of_earBounds D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf2 hE.1 hE.2)⟩
    · have ⟨hB, hK, hd, hdL⟩ := hBLo 58 16 10 4 (by simp) (by native_decide)
      dsimp only at hGCLo hGCHi hGTLo hGTHi hFLo hFHi
      have hf2 : (dddFaces D).card = 2 := by omega
      have ⟨hc1, hc2⟩ := hC1 hdL (Or.inr hGTHi)
      exact ⟨mkHigherDCatalogRow (pis := [58]) (fun _ h => h) (by decide) md26_f2_pi58_ok hK (by decide)
        (md26_f2_pi58_mem_of_deg56 D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf2
          (hEarDeg.md26_f2_g3_deg56 D hT hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf2 (Or.inl (by omega)) (by omega) (by omega)))⟩
    · have ⟨hB, hK, hd, hdL⟩ := hBLo 58 16 10 4 (by simp) (by native_decide)
      dsimp only at hGCLo hGCHi hGTLo hGTHi hFLo hFHi
      have hf2 : (dddFaces D).card = 2 := by omega
      have ⟨hc1, hc2⟩ := hC1 hdL (Or.inr hGTHi)
      exact ⟨mkHigherDCatalogRow (pis := [58]) (fun _ h => h) (by decide) md26_f2_pi58_ok hK (by decide)
        (md26_f2_pi58_mem_of_deg56 D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf2
          (hEarDeg.md26_f2_g3_deg56 D hT hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf2 (Or.inr (by omega)) (by omega) (by omega)))⟩
    · have ⟨hB, hK, hd, hdL⟩ := hBLo 59 17 9 4 (by simp) (by native_decide)
      dsimp only at hGCLo hGCHi hGTLo hGTHi hFLo hFHi
      have hf2 : (dddFaces D).card = 2 := by omega
      have ⟨hc1, hc2⟩ := hC1 hdL (Or.inr hGTHi)
      exact ⟨mkHigherDCatalogRow (pis := [59, 60]) (fun _ h => h) (by decide) md71_f2_catalog_covers_enumD4F2Ear_ok hK (by decide)
        (md71_f2_mem_of_earBounds D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf2
          (hEarDeg.md71_f2_deg46 D hT hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf2 (by omega) (by omega)))⟩

/-- Direct `corePeelTable` wrapper: plug in `fd[129, 133, 161, 132]` slice exclusions and get
all `5/5` higher-`d` `k3Tree` catalog alignments (`md[25, 26, 28, 70, 71]`, all `11/11` sub-boxes). -/
theorem k3TreeHigherDCatalog_all5_of_corePeel
    (hCP : K3HigherDEarCorePeelHyp)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Tree)
    (hInBox : extractDomainPoint D ∈ box)
    (iCell : Nat) (e : K3TreeSubBoxEntry) (he : e ∈ k3TreeSubBoxTable)
    (hMatch : treeEntryMatchesBox e iCell box = true)
    (hIdxLe : ∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size)
    (hReal : ∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true)
    (hCell : e.cellIdx ∈ [25, 26, 28, 70, 71]) :
    Nonempty (K3TreeCatalogRow D hT box hInBox (k3Tree_subBox_params hMem).1 e hIdxLe hReal) :=
  k3TreeHigherDCatalog_all5 (k3HigherDEarDegBoundsEx_of_corePeel hCP) D hT hMem hInBox iCell e he hMatch hIdxLe hReal hCell

end

end DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar
