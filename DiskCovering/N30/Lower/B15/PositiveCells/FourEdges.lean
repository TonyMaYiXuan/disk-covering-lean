module

public import DiskCovering.N30.Lower.B15.PositiveCells.FourCliques

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.FourCensus
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open scoped BigOperators
private theorem edge_row : ∀ b : Fin 4→Bool,multiplicity b≤2 →
    multiplicity b+(if multiplicity b=0 then 1 else 0)=1+intersections b := by decide +kernel

noncomputable section
open scoped Classical
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (v : Fin 4 ↪ Fin D.m)

abbrev innerEdges := DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges D.center (interiorSites D.center)
def edgeMask (E : Finset (Fin D.m)) (i : Fin 4) : Bool:=decide (v i∈E)
def shellEdges := (innerEdges D).filter (fun e=>multiplicity (edgeMask D v e)=0)

private theorem mask_card (E : Finset (Fin D.m)) :
    multiplicity (edgeMask D v E)=(Finset.univ.filter (fun i=>v i∈E)).card := by
  simp only [multiplicity,edgeMask,Finset.card_filter,decide_eq_true_eq]

private theorem two_vertices {e : Finset (Fin D.m)} (he : e∈innerEdges D) :
    multiplicity (edgeMask D v e)≤2 := by
  let T:=Finset.univ.filter (fun i=>v i∈e)
  have sub : T.image v⊆e:=by
    intro x hx;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx;exact (Finset.mem_filter.mp hi).2
  have h:=Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ v.injective,DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edge_card_two he] at h
  rw [mask_card];exact h

private theorem edge_endpoints {e : Finset (Fin D.m)} (he : e∈innerEdges D)
    {a b : Fin D.m} (ne : a≠b) (ha : a∈e) (hb : b∈e) :
    e={a,b} ∧ VoronoiAdjacent D.center a b := by
  have sub : ({a,b}:Finset _)⊆e:=Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
  have eq : {a,b}=e:=Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair ne,DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edge_card_two he])
  exact ⟨eq.symm,(pair_mem_voronoiEdges_iff D.center a b).mp (eq.symm ▸ (Finset.mem_filter.mp he).1)⟩

private theorem edge_of_pair {a b : Fin D.m} (ha : a∈interiorSites D.center) (hb : b∈interiorSites D.center)
    (h : VoronoiAdjacent D.center a b) : {a,b}∈innerEdges D :=
  Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff _ _ _).mpr h,Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩⟩

private theorem vertex_edges {z : Fin D.m} (deep : z∈deepSites D.center) :
    ((innerEdges D).filter (fun e=>z∈e)).card=(neighbors D.center z).card := by
  let N:=neighbors D.center z
  let edge (i : Fin D.m) : Finset (Fin D.m):={z,i}
  have eq : (innerEdges D).filter (fun e=>z∈e)=N.image edge:=by
    ext e
    constructor
    · intro he
      obtain ⟨actual,ze⟩:=Finset.mem_filter.mp he
      let E : Edge D.center:=⟨e,(Finset.mem_filter.mp actual).1⟩
      have mem : z=E.src ∨ z=E.dst:=(E.mem_iff z).mp ze
      rcases mem with h|h
      · exact Finset.mem_image.mpr ⟨E.dst,mem_neighbors.mpr (h.symm ▸ E.adjacent),by dsimp only [edge]; rw [h];exact E.val_eq.symm⟩
      · exact Finset.mem_image.mpr ⟨E.src,mem_neighbors.mpr (h.symm ▸ Classification.TwoDeepEdge.symmetry E.adjacent),
          by dsimp only [edge]; rw [h, Finset.pair_comm];exact E.val_eq.symm⟩
    · intro he
      obtain ⟨i,h,rfl⟩:=Finset.mem_image.mp he
      have adj:=mem_neighbors.mp h
      have parts:=Finset.mem_sdiff.mp deep
      exact Finset.mem_filter.mpr ⟨edge_of_pair D parts.1 (deep_neighbor_interior parts.1 parts.2 adj) adj,by simp [edge]⟩
  rw [eq]
  apply Finset.card_image_iff.mpr
  intro x hx y hy same
  have h : x∈({z,y}:Finset _):=by dsimp only [edge] at same; exact same ▸ (show x∈({z,x}:Finset _) by simp)
  simpa only [Finset.mem_insert,Finset.mem_singleton,(mem_neighbors.mp hx).1.symm,false_or] using h

private theorem distinct_pair (k : Fin 6) : (pair k).1≠(pair k).2 := by fin_cases k <;> decide

private theorem pair_edges (deep : ∀ i,v i∈deepSites D.center) (k : Fin 6) :
    (∑ e∈innerEdges D,if edgeMask D v e (pair k).1 && edgeMask D v e (pair k).2 then 1 else 0 : ℕ)=
      if k∈edges D v then 1 else 0 := by
  let a:=v (pair k).1
  let b:=v (pair k).2
  let E:=(innerEdges D).filter (fun e=>edgeMask D v e (pair k).1 && edgeMask D v e (pair k).2)
  have ne : a≠b:=v.injective.ne (distinct_pair k)
  have mem (e : Finset _) : e∈E ↔ e∈innerEdges D ∧ a∈e ∧ b∈e:=by simp [E,edgeMask,a,b]
  rw [←Finset.card_filter]
  change E.card=_
  by_cases h : k∈edges D v
  · have adj : VoronoiAdjacent D.center a b:=(Finset.mem_filter.mp h).2
    have eq : E={{a,b}}:=by
      ext e
      rw [mem,Finset.mem_singleton]
      constructor
      · rintro ⟨he,ha,hb⟩;exact (edge_endpoints D he ne ha hb).1
      · rintro rfl;exact ⟨edge_of_pair D (Finset.mem_sdiff.mp (deep _)).1 (Finset.mem_sdiff.mp (deep _)).1 adj,by simp,by simp⟩
    simp [h,eq]
  · have nil : E=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨base,ha,hb⟩:=(mem e).mp he
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(edge_endpoints D base ne ha hb).2⟩)
    simp [h,nil]

theorem shell_edge_sum (deep : ∀ i,v i∈deepSites D.center) :
    (∑ i,(neighbors D.center (v i)).card)+(shellEdges D v).card=(innerEdges D).card+(edges D v).card := by
  have all:=Finset.sum_congr (s₁:=innerEdges D) rfl (fun e he=>edge_row (edgeMask D v e) (two_vertices D v he))
  have verts : (∑ e∈innerEdges D,multiplicity (edgeMask D v e))=∑ i,(neighbors D.center (v i)).card:=by
    unfold multiplicity
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [edgeMask,decide_eq_true_eq,←Finset.card_filter] using vertex_edges D (deep i)
  have pairs : (∑ e∈innerEdges D,intersections (edgeMask D v e))=(edges D v).card:=by
    unfold intersections
    rw [Finset.sum_comm]
    simp_rw [pair_edges D v deep]
    rw [←Finset.card_filter];simp
  simp only [Finset.sum_add_distrib,verts,pairs,Finset.sum_const,smul_eq_mul,mul_one] at all
  simpa only [shellEdges,Finset.card_filter] using all

theorem original_shell_count {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15) (hN : M.count=30)
    (P : Data M.diagram.center (originalBlock M.root)) (size : P.size=11) {v : Fin 4 ↪ Fin M.diagram.m}
    (A : MotherProfile M.diagram v) : (shellEdges M.diagram v).card=11+count M.diagram v 0 := by
  have hm:=M.same_count
  have full : originalBlock M.root=interiorSites M.diagram.center:=Classification.ShortCaps.fifteen_block M hB (by omega)
  have own:=owner_partition M.diagram
  have card : (originalBlock M.root).card=15:=by rw [full];omega
  have sub : deepSites M.diagram.center⊆originalBlock M.root:=by rw [full];exact Finset.sdiff_subset
  have cnt:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edge_count M.diagram.normalizedCover M.root M.deep sub (by omega) P
  have e : (innerEdges M.diagram).card=31:=by change (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges M.diagram.center _).card=_;rw [←full];omega
  have goals:=shell_edge_sum M.diagram v (fun i=>A.whole ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [e] at goals
  rcases A.options with ⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> omega

end
end DiskCovering.N30.Lower.B15.PositiveCells.FourCensus
