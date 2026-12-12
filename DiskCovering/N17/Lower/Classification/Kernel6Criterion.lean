module

public import DiskCovering.N17.Lower.Classification.Kernels45
public import DiskCovering.N17.Lower.Classification.InnerEuler
public import DiskCovering.N17.Lower.Classification.Kernel6Certificate

@[expose] public section

/-! The six-point finite gate consumes the complete real III face table
and the complete real II edge set, transported through the actual supported
Hamiltonian cycle.  The resulting three templates describe all III faces.
-/

namespace DiskCovering.N17.Lower.Classification
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open Geometry.UnitDiskVoronoi
open Geometry.FiniteComplex.FiniteTriangleFan
open scoped BigOperators Classical

noncomputable section

namespace PreparedCover

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem inner_boundary_pair_card_one {u v : Fin 17} (he : (u,v) ∈ G.innerBoundary) :
    ((innerVoronoiFaces G.centers).filter (fun f => u ∈ f.val ∧ v ∈ f.val)).card = 1 := by
  classical
  have hkeep := Finset.mem_filter.mp he
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp hkeep.1
  obtain ⟨hne,_,_,_,huf,hvf,_,_⟩ := f.positive_edge_side G.normalized.no_three_collinear _ hef
  apply Finset.card_eq_one.mpr
  refine ⟨f,?_⟩
  ext g
  simp only [Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨hg,hu,hv⟩
    rcases (g.positive_edge_iff_pair (u,v) hne).mpr ⟨hu,hv⟩ with hpos | hneg
    · exact positive_actual_edge_unique G.normalized.distinct G.normalized.no_three_collinear
        G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter g f _ hpos hef
    · exact False.elim (hkeep.2 (Finset.mem_biUnion.mpr ⟨g,hg,hneg⟩))
  · intro hg
    subst g
    exact ⟨hf,huf,hvf⟩

end PreparedCover

namespace SupportedCycle
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G) (h : S.cycle.length = 6)

def sixState : DiskCovering.N17.Lower.Classification.Kernel6Certificate.State := fun j =>
  if actualInnerFaceState G.centers (S.siteOfLength h) DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots j ≠ 0 then 1 else 0

theorem sixState_present (j : Fin 20) : S.sixState h j ≠ 0 ↔
    actualInnerFaceState G.centers (S.siteOfLength h) DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots j ≠ 0 := by
  simp [sixState]

theorem six_face_count : DiskCovering.N17.Lower.Classification.Kernel6Certificate.faceCount (S.sixState h) =
    Fintype.card G.InnerFace := by
  let e : {j : Fin 20 // S.sixState h j ≠ 0} ≃
      {j : Fin 20 // actualInnerFaceState G.centers (S.siteOfLength h)
        DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots j ≠ 0} :=
    { toFun := fun j => ⟨j.val,(S.sixState_present h j.val).mp j.property⟩
      invFun := fun j => ⟨j.val,(S.sixState_present h j.val).mpr j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    DiskCovering.N17.Lower.Classification.Kernel6Certificate.faceCount (S.sixState h) =
        Fintype.card {j : Fin 20 // S.sixState h j ≠ 0} := by
      unfold DiskCovering.N17.Lower.Classification.Kernel6Certificate.faceCount
      symm
      exact Fintype.card_of_subtype _ (by simp)
    _ = Fintype.card {j : Fin 20 // actualInnerFaceState G.centers (S.siteOfLength h)
        DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots j ≠ 0} := Fintype.card_congr e
    _ = Fintype.card G.InnerFace :=
      Fintype.card_congr (actualInnerSlotsEquiv (S.siteOfLength h)
        (S.siteOfLength_injective h) (S.siteOfLength_covers h)
        DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots_complete)

theorem six_multiplicity (u v : Fin 6) :
    DiskCovering.N17.Lower.Classification.Kernel6Certificate.multiplicity (S.sixState h) u v =
      ((innerVoronoiFaces G.centers).filter
        (fun f => S.siteOfLength h u ∈ f.val ∧ S.siteOfLength h v ∈ f.val)).card := by
  have hm := actualInner_edgeMultiplicity (S.siteOfLength h) (S.siteOfLength_injective h)
    (S.siteOfLength_covers h) DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots_complete u v
  simpa [DiskCovering.N17.Lower.Classification.Kernel6Certificate.multiplicity,edgeMultiplicity,← S.sixState_present h] using hm

theorem siteOfLength_inner {n : ℕ} (hn : S.cycle.length = n) (i : Fin n) :
    G.InnerSite (S.siteOfLength hn i) :=
  S.vertex_inner ((finCongr hn).symm i)

theorem six_adj_iff (u v : Fin 6) :
    (DiskCovering.N17.Lower.Classification.Kernel6Certificate.graph (S.sixState h)).Adj u v ↔
      VoronoiAdjacent G.centers (S.siteOfLength h u) (S.siteOfLength h v) := by
  let site := S.siteOfLength h
  have hinj := S.siteOfLength_injective h
  constructor
  · rintro ⟨hne,j,hj,hu,hv⟩
    have hp := (S.sixState_present h j).mp hj
    obtain ⟨f,hf,hval⟩ := (actualInnerFaceState_present G.centers site
      DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots j).mp hp
    have huf : site u ∈ f.val := by rw [hval]; exact Finset.mem_image.mpr ⟨u,hu,rfl⟩
    have hvf : site v ∈ f.val := by rw [hval]; exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
    exact ⟨hinj.ne hne,f.witness,G.face_witness_cell f _ huf,G.face_witness_cell f _ hvf⟩
  · intro hadj
    let e : ActualEdge G.centers := ⟨s(site u,site v), by
      simpa only [SimpleGraph.mem_edgeSet, actualLinkSkeleton, voronoiDualGraph] using hadj⟩
    have hei : G.InnerEdge e := by
      have hp := actualEdge_endpoints e
      change s(actualEdgeSrc e,actualEdgeDst e) = s(site u,site v) at hp
      rcases Sym2.eq_iff.mp hp with ⟨hs,hd⟩ | ⟨hs,hd⟩
      · exact ⟨hs.symm ▸ S.siteOfLength_inner h u,hd.symm ▸ S.siteOfLength_inner h v⟩
      · exact ⟨hs.symm ▸ S.siteOfLength_inner h v,hd.symm ▸ S.siteOfLength_inner h u⟩
    obtain ⟨f,hf,hef⟩ := S.inner_edge_has_face e hei
    have huv := (f.linkTriangle_edge (site u) (site v)).mp hef
    obtain ⟨j,hj,_⟩ := inner_face_unique_slot site hinj (S.siteOfLength_covers h)
      DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots_complete f hf
    have hp := (actualInnerFaceState_present G.centers site DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots j).mpr
      ⟨f,hf,hj⟩
    have hu : u ∈ vertices (DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots j) := by
      have huf := huv.2.1
      rw [hj] at huf
      obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp huf
      exact hinj hea ▸ ha
    have hv : v ∈ vertices (DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots j) := by
      have hvf := huv.2.2
      rw [hj] at hvf
      obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp hvf
      exact hinj hea ▸ ha
    exact ⟨fun he => hadj.1 (congrArg site he),j,(S.sixState_present h j).mpr hp,hu,hv⟩

def sixEdgeMap (e : (DiskCovering.N17.Lower.Classification.Kernel6Certificate.graph (S.sixState h)).edgeSet) :
    {d : ActualEdge G.centers // G.InnerEdge d} := by
  let a := e.val.out.1
  let b := e.val.out.2
  have hep : s(a,b) = e.val := e.val.out_eq
  have hadj : (DiskCovering.N17.Lower.Classification.Kernel6Certificate.graph (S.sixState h)).Adj a b := by
    have hp := e.property
    rw [← hep] at hp
    simpa only [SimpleGraph.mem_edgeSet] using hp
  let d : ActualEdge G.centers := ⟨Sym2.map (S.siteOfLength h) e.val,by
    rw [← hep,Sym2.map_mk]
    simpa only [SimpleGraph.mem_edgeSet, actualLinkSkeleton, voronoiDualGraph] using
      (S.six_adj_iff h a b).mp hadj⟩
  refine ⟨d,?_⟩
  have hp := actualEdge_endpoints d
  change s(actualEdgeSrc d,actualEdgeDst d) = Sym2.map (S.siteOfLength h) e.val at hp
  rw [← hep,Sym2.map_mk] at hp
  rcases Sym2.eq_iff.mp hp with ⟨hs,hd⟩ | ⟨hs,hd⟩
  · exact ⟨hs.symm ▸ S.siteOfLength_inner h a,hd.symm ▸ S.siteOfLength_inner h b⟩
  · exact ⟨hs.symm ▸ S.siteOfLength_inner h b,hd.symm ▸ S.siteOfLength_inner h a⟩

theorem sixEdgeMap_val (e : (DiskCovering.N17.Lower.Classification.Kernel6Certificate.graph (S.sixState h)).edgeSet) :
    (S.sixEdgeMap h e).val.val = Sym2.map (S.siteOfLength h) e.val := rfl

theorem sixEdgeMap_bijective : Function.Bijective (S.sixEdgeMap h) := by
  have hinj := S.siteOfLength_injective h
  have hmap : Function.Injective (Sym2.map (S.siteOfLength h)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ heq
    simp only [Sym2.map_mk,Sym2.eq_iff] at heq ⊢
    rcases heq with ⟨hac,hbd⟩ | ⟨had,hbc⟩
    · exact Or.inl ⟨hinj hac,hinj hbd⟩
    · exact Or.inr ⟨hinj had,hinj hbc⟩
  refine ⟨?_,?_⟩
  · intro e f heq
    apply Subtype.ext
    apply hmap
    exact congrArg (fun d => d.val.val) heq
  · rintro ⟨d,hd⟩
    have hsrc : ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell G.centers (actualEdgeSrc d) q := by
      simpa only [DiskCovering.N17.Lower.Classification.PreparedCover.InnerSite,unitBoundaryCells,Finset.mem_filter,
        Finset.mem_univ,true_and] using hd.1
    have hdst : ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell G.centers (actualEdgeDst d) q := by
      simpa only [DiskCovering.N17.Lower.Classification.PreparedCover.InnerSite,unitBoundaryCells,Finset.mem_filter,
        Finset.mem_univ,true_and] using hd.2
    obtain ⟨a,ha⟩ := S.siteOfLength_covers h _ hsrc
    obtain ⟨b,hb⟩ := S.siteOfLength_covers h _ hdst
    have hab : (DiskCovering.N17.Lower.Classification.Kernel6Certificate.graph (S.sixState h)).Adj a b := by
      apply (S.six_adj_iff h a b).mpr
      rw [ha,hb]
      exact actualEdge_adj d
    let e : (DiskCovering.N17.Lower.Classification.Kernel6Certificate.graph (S.sixState h)).edgeSet :=
      ⟨s(a,b),by simpa only [SimpleGraph.mem_edgeSet] using hab⟩
    refine ⟨e,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [S.sixEdgeMap_val]
    change Sym2.map (S.siteOfLength h) s(a,b) = d.val
    rw [Sym2.map_mk,ha,hb,actualEdge_endpoints]

theorem six_edge_count : DiskCovering.N17.Lower.Classification.Kernel6Certificate.edgeCount (S.sixState h) =
    Fintype.card {e : ActualEdge G.centers // G.InnerEdge e} := by
  have hc := Fintype.card_congr (Equiv.ofBijective (S.sixEdgeMap h) (S.sixEdgeMap_bijective h))
  simpa only [DiskCovering.N17.Lower.Classification.Kernel6Certificate.edgeCount,SimpleGraph.edgeFinset_card] using hc

theorem six_admissible : DiskCovering.N17.Lower.Classification.Kernel6Certificate.Admissible (S.sixState h) := by
  refine ⟨?_,?_,?_⟩
  · rw [S.six_face_count h,S.six_edge_count h]
    have he := S.inner_euler
    have hi : G.innerCount = 6 := S.length_eq_inner.symm.trans h
    simpa only [hi] using he
  · intro i
    rw [S.six_multiplicity h]
    exact G.inner_boundary_pair_card_one (S.siteOfLength_boundary h i)
  · intro u v huv
    have hbound := actualInner_edgeMultiplicity_le_two G.normalized.distinct
      G.normalized.no_three_collinear G.normalized.no_four_cocircular
      G.normalized.no_boundary_circumcenter (S.siteOfLength h)
      (S.siteOfLength_injective h) (S.siteOfLength_covers h)
      DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots_complete u v huv
    have hm := actualInner_edgeMultiplicity (S.siteOfLength h) (S.siteOfLength_injective h)
      (S.siteOfLength_covers h) DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots_complete u v
    rw [hm] at hbound
    simpa only [S.six_multiplicity h] using hbound

/-- All three six-point templates are realized by their original site
labels.  The equality contains all actual III faces in both directions. -/
theorem hexagonal_kernel_of_check (hc : DiskCovering.N17.Lower.Classification.Kernel6Certificate.check = true) :
    ∃ kind : Fin 3, ∃ shift : Fin 6, ∃ reflected : Bool,
      (innerVoronoiFaces G.centers).image Subtype.val =
        Finset.univ.image (fun k : Fin 4 =>
          (vertices (DiskCovering.N17.Lower.Classification.Kernel6Certificate.template kind k)).image
            (S.siteOfLength h ∘ DiskCovering.N17.Lower.Classification.Kernel6Certificate.dihedral shift reflected)) := by
  classical
  obtain ⟨kind,shift,reflected,hmatch⟩ := DiskCovering.N17.Lower.Classification.Kernel6Certificate.sound_of_check hc _ (S.six_admissible h)
  refine ⟨kind,shift,reflected,?_⟩
  ext s
  constructor
  · intro hs
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j,hj,_⟩ := inner_face_unique_slot (S.siteOfLength h)
      (S.siteOfLength_injective h) (S.siteOfLength_covers h)
      DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots_complete f hf
    have hp := (S.sixState_present h j).mpr
      ((actualInnerFaceState_present G.centers (S.siteOfLength h)
        DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots j).mpr ⟨f,hf,hj⟩)
    obtain ⟨k,hk⟩ := (hmatch j).mp hp
    refine Finset.mem_image.mpr ⟨k,Finset.mem_univ _,?_⟩
    rw [hj,hk,Finset.image_image]
  · intro hs
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hs
    let vs := (vertices (DiskCovering.N17.Lower.Classification.Kernel6Certificate.template kind k)).image
      (DiskCovering.N17.Lower.Classification.Kernel6Certificate.dihedral shift reflected)
    have hvcard : vs.card = 3 := by
      rw [Finset.card_image_of_injective _ (DiskCovering.N17.Lower.Classification.Kernel6Certificate.dihedral_injective shift reflected)]
      exact DiskCovering.N17.Lower.Classification.Kernel6Certificate.template_card kind k
    obtain ⟨j,hj,_⟩ := DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots_complete vs hvcard
    have hp := (hmatch j).mpr ⟨k,hj⟩
    obtain ⟨f,hf,hval⟩ := (actualInnerFaceState_present G.centers (S.siteOfLength h)
      DiskCovering.N17.Lower.Classification.Kernel6Certificate.slots j).mp ((S.sixState_present h j).mp hp)
    refine Finset.mem_image.mpr ⟨f,hf,?_⟩
    rw [hval,hj,Finset.image_image]

end SupportedCycle
end
end DiskCovering.N17.Lower.Classification
