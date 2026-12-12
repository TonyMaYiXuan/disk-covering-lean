module

public import DiskCovering.N29.Lower.Classification.ShellCount
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar

@[expose] public section

/-! A full low-degree interior star of the actual 28-site, 15-owner disk.
The autonomous block and its ten or more boundary vertices give the
stronger edge bound directly, including all outside attachments. -/
namespace DiskCovering.N29.Lower.B15.Classification.FifteenDegree
open DiskCovering.N29.Lower.Classification (Autonomous DiagramLabels Rim block_shell_labels diskEdges normalized_edges ownerShell positiveOwners)
open Geometry.Basic (unitDisk_iff)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Geometry.CentralPatch.CentralPatchBoundary Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

theorem unique_neighbor {n : ℕ} {c : Fin n → Point} (u : InteriorVertex c) {k : Fin n}
    (hk : k ∈ interiorSites c \ originalBlock u) :
    ((originalBlock u).filter (fun i => ({k,i} : Finset (Fin n)) ∈ voronoiEdges c)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra ab
  obtain ⟨aQ,ak⟩ := Finset.mem_filter.mp ha
  obtain ⟨bQ,bk⟩ := Finset.mem_filter.mp hb
  obtain ⟨kI,kout⟩ := Finset.mem_sdiff.mp hk
  let α : InteriorVertex c := ⟨a,originalBlock_subset u aQ⟩
  let β : InteriorVertex c := ⟨b,originalBlock_subset u bQ⟩
  let κ : InteriorVertex c := ⟨k,kI⟩
  apply kout
  exact (mem_originalBlock u κ).mpr (Combinatorics.RootBlock.mem_of_two_neighbors (adj c) (adj_symm c)
    ((mem_originalBlock u α).mp aQ) ((mem_originalBlock u β).mp bQ)
    (fun eq => ab (congrArg Subtype.val eq)) ((pair_mem_voronoiEdges_iff c k a).mp ak)
    ((pair_mem_voronoiEdges_iff c k b).mp bk))

private theorem inner_edge_bound {n : ℕ} {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    (u : InteriorVertex c) (hs : u.val∉shellSites c) (hd : deepSites c⊆originalBlock u)
    (P : Data c (originalBlock u)) (hI : (interiorSites c).card=13)
    (hS : 10≤P.size) (hQ : 10≤(originalBlock u).card) :
    ((voronoiEdges c).filter (fun f => f ⊆ interiorSites c)).card ≤ 26 := by
  classical
  let E := voronoiEdges c
  let Q := originalBlock u
  let I := interiorSites c
  let T := I \ Q
  let E₀ := Geometry.CentralPatch.CentralPatchEuler.edges c Q
  let N := fun k => Q.filter (fun i => ({k,i}:Finset (Fin n)) ∈ E)
  let B := fun k => (N k).image (fun i => ({k,i}:Finset (Fin n)))
  have bt : (T.biUnion B).card ≤ T.card := by
    simpa using Finset.card_biUnion_le_card_mul T B 1 (fun k hk =>
      (Finset.card_image_le).trans (unique_neighbor u hk))
  have inc : E.filter (fun f => f⊆I) ⊆ E₀ ∪ (T.biUnion B) ∪ T.powersetCard 2 := by
    intro f hf
    obtain ⟨fe,fi⟩ := Finset.mem_filter.mp hf
    have sz := ((mem_voronoiEdges_iff c f).mp fe).1
    obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp sz
    have ai := fi (by simp : a∈({a,b}:Finset (Fin n)))
    have bi := fi (by simp : b∈({a,b}:Finset (Fin n)))
    by_cases aq : a∈Q <;> by_cases bq : b∈Q
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨fe,by simpa [Finset.insert_subset_iff] using And.intro aq bq⟩))
    · apply Finset.mem_union_left _; apply Finset.mem_union_right _
      apply Finset.mem_biUnion.mpr
      have swap : ({b,a}:Finset (Fin n))={a,b} := Finset.pair_comm _ _
      refine ⟨b,Finset.mem_sdiff.mpr ⟨bi,bq⟩,Finset.mem_image.mpr ⟨a,?_,swap⟩⟩
      exact Finset.mem_filter.mpr ⟨aq,swap.symm ▸ fe⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_sdiff.mpr ⟨ai,aq⟩,Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨bq,fe⟩,rfl⟩⟩))
    · apply Finset.mem_union_right _; apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨ai,aq⟩, ?_⟩, sz⟩
      exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨bi,bq⟩)
  have ct : T.card+Q.card=13 := (Finset.card_sdiff_add_card_eq_card (originalBlock_subset u)).trans hI
  have ct3 : T.card≤3 := by change 10≤Q.card at hQ; omega
  have c2 : (T.powersetCard 2).card ≤ T.card := by
    rw [Finset.card_powersetCard]
    have cases : T.card=0 ∨ T.card=1 ∨ T.card=2 ∨ T.card=3 := by omega
    rcases cases with eq | eq | eq | eq <;> rw [eq] <;> decide
  have Esize : E₀.card+P.size+3=3*Q.card := Geometry.CentralPatch.CentralPatchEuler.edge_count h u hs hd (by omega) P
  have c₁ := Finset.card_union_le E₀ (T.biUnion B)
  have c₂ := Finset.card_union_le (E₀∪T.biUnion B) (T.powersetCard 2)
  have c₃ := Finset.card_le_card inc
  change (E.filter (fun f => f⊆I)).card ≤ 26
  omega

private theorem incident_count {n : ℕ} {c : Fin n → Point} (i : Fin n) :
    (neighbors c i).card = ((voronoiEdges c).filter (fun e => i∈e)).card := by
  classical
  let edge := fun j => ({i,j} : Finset (Fin n))
  have img : (neighbors c i).image edge=(voronoiEdges c).filter (fun e => i∈e) := by
    ext e
    constructor
    · intro he; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff c i j).mpr (mem_neighbors.mp hj),by simp [edge]⟩
    · intro he
      obtain ⟨eE,ie⟩ := Finset.mem_filter.mp he
      obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp ((mem_voronoiEdges_iff c e).mp eE).1
      simp only [Finset.mem_insert,Finset.mem_singleton] at ie
      rcases ie with rfl | rfl
      · exact Finset.mem_image.mpr ⟨b,mem_neighbors.mpr ((pair_mem_voronoiEdges_iff c _ _).mp eE),rfl⟩
      · rw [Finset.pair_comm] at eE ⊢
        exact Finset.mem_image.mpr ⟨a,mem_neighbors.mpr ((pair_mem_voronoiEdges_iff c _ _).mp eE),rfl⟩
  have inj : Set.InjOn edge (neighbors c i) := by
    intro j hj k hk eq
    have hji := (mem_neighbors.mp hj).1.symm
    have mem : j∈edge k := eq ▸ (by simp [edge] : j∈edge j)
    exact (Finset.mem_insert.mp mem).resolve_left hji |> Finset.mem_singleton.mp
  rw [←img,Finset.card_image_iff.mpr inj]

theorem low_degree {n : ℕ} {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    (C : BoundaryCycle c) (hr : r<1/2) (u : InteriorVertex c) (hs : u.val∉shellSites c)
    (hd : deepSites c⊆originalBlock u) (P : Data c (originalBlock u)) (hS : 10≤P.size)
    (hQ : 10≤(originalBlock u).card) (hn : n=28) (hB : C.count=15) :
    ∃ i∈interiorSites c,(neighbors c i).card≤5 := by
  classical
  let E := voronoiEdges c
  let I := interiorSites c
  let T := E.filter (fun e => e⊆I)
  have hO := C.count_eq_boundary_card
  have hpart : I.card+(unitBoundaryCells c).card=n := by
    simpa [I,interiorSites] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (unitBoundaryCells c))
  have hI : I.card=13 := by omega
  have cap : T.card≤26 := inner_edge_bound h u hs hd P hI hS hQ
  let : NeZero n := ⟨by omega⟩
  have χ := voronoi_dual_euler c (fun i => (unitDisk_iff _).mpr (by
    nlinarith [h.radial_wall i,sq_nonneg r])) h.no_four_cocircular
  have hf := (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.face_count C) h hr
  have eSize : E.card=66 := by change (voronoiEdges c).card=66; omega
  have rim := (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges_card C) (by omega)
  have diff : (E \ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C)).card+(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C).card=E.card :=
    Finset.card_sdiff_add_card_eq_card ((Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges_subset C) (by omega))
  have outside : (E \ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C)).card = 51 := by
    rw [rim, hB, eSize] at diff
    omega
  have per (e) (he : e∈E) : (I.filter (fun i => i∈e)).card ≤
      (if e∈T then 1 else 0)+(if e∈E \ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) then 1 else 0) := by
    have fs := ((mem_voronoiEdges_iff c e).mp he).1
    have interEq : I.filter (fun i => i∈e)=e∩I := by ext a; simp [and_comm]
    rw [interEq]
    by_cases er : e∈(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C)
    · obtain ⟨j,_,ej⟩ := Finset.mem_image.mp er
      have oj (j : Fin C.count) : C.owner j∉I :=
        fun hk => mem_interiorSites.mp hk ((C.owner_range _).mpr ⟨j,rfl⟩)
      have empty : e∩I=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨hkE,hkI⟩ := Finset.mem_inter.mp hk
        rw [←ej] at hkE
        simp only [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,Finset.mem_insert,Finset.mem_singleton] at hkE
        rcases hkE with rfl | rfl <;> exact oj _ hkI
      rw [empty]; simp
    · have es := Finset.mem_sdiff.mpr ⟨he,er⟩
      simp only [es,ite_true]
      by_cases ei : e∈T
      · simp only [ei,ite_true]; exact (Finset.card_le_card Finset.inter_subset_left).trans_eq fs
      · simp only [ei,ite_false,zero_add]
        have lt : e∩I ⊂ e := by
          constructor
          · exact Finset.inter_subset_left
          · intro sub
            apply ei
            exact Finset.mem_filter.mpr ⟨he,fun k hk => (Finset.mem_inter.mp (sub hk)).2⟩
        have := Finset.card_lt_card lt
        omega
  have H := Finset.sum_le_sum (fun e (he : e∈E) => per e he)
  have swap : (∑ i∈I,(neighbors c i).card)=∑ e∈E,(I.filter (fun i => i∈e)).card := by
    have left (i) : (neighbors c i).card = ∑ e∈E,(if i∈e then 1 else 0 : ℕ) := by
      rw [Finset.sum_boole]
      exact incident_count i
    have right (e : Finset (Fin n)) : (I.filter (fun i => i∈e)).card =
        ∑ i∈I,(if i∈e then 1 else 0 : ℕ) := by
      simp only [Finset.sum_boole, Nat.cast_id]
    simp_rw [left, right]
    exact Finset.sum_comm
  rw [←swap,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole] at H
  have f₁ : E.filter (fun e => e∈T)=T := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
  have f₂ : E.filter (fun e => e∈E \ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C))=E \ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) := by ext e; simp
  rw [f₁,f₂,outside] at H
  by_contra! high
  have lower : ∑ _i∈I,6 ≤ ∑ i∈I,(neighbors c i).card := Finset.sum_le_sum (fun i hi => high i hi)
  simp only [Finset.sum_const,hI,nsmul_eq_mul,Nat.cast_id] at lower
  exact (by decide : ¬ (78 : ℕ) ≤ 77) (lower.trans (H.trans (Nat.add_le_add_right cap 51)))

/-- An original nonowner and all its original incident edges, including
any exterior attachments.  Normalized private-cell geometry ensures at
least four incident edges, while the full cardinal sum rules out six. -/
theorem original {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hn : n=28) (hO : (positiveOwners d).card=15)
    (hs : 10≤(ownerShell Q (positiveOwners d) (diskEdges K.1)).card) :
    ∃ i : Fin n, i∉positiveOwners d ∧
      (((diskEdges K.1).filter (fun e => i∈e)).card=4 ∨
       ((diskEdges K.1).filter (fun e => i∈e)).card=5) := by
  obtain ⟨_,_,_,hρ,c,C,u,ha,hF,_,hroot,_,hQ⟩ := A.samples 1 zero_lt_one
  subst Q
  have hqt := A.ten
  have part : (interiorSites c).card+(positiveOwners d).card=n := by
    simpa [interiorSites,ha.boundary_labels] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (unitBoundaryCells c))
  have hd := all_deep_in_originalBlock ha.normalized ha.privatePoints u (by omega)
  obtain ⟨P⟩ := Geometry.CentralPatch.CentralPatchBoundary.exists_data ha.normalized u hroot hd (by omega)
  rw [block_shell_labels ha C (by linarith) hF u,←P.size_eq_shell_card] at hs
  obtain ⟨i,hi,deg⟩ := low_degree ha.normalized C (by linarith) u hroot hd P hs hqt hn
    (C.count_eq_boundary_card.trans ((congrArg Finset.card ha.boundary_labels).trans hO))
  have h4 := interior_degree_at_least_four ha.normalized ha.privatePoints i (mem_interiorSites.mp hi)
  have bind := normalized_edges C ha.normalized (by linarith)
  rw [hF] at bind
  refine ⟨i,ha.boundary_labels ▸ mem_interiorSites.mp hi,?_⟩
  rw [bind,←incident_count]
  omega

end
end DiskCovering.N29.Lower.B15.Classification.FifteenDegree
