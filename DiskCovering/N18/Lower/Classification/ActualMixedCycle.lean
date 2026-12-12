module

public import DiskCovering.N18.Lower.Classification.CapFanLabeling
public import DiskCovering.N18.Lower.Classification.SupportExtractionInner

@[expose] public section

/-!
The actual BI dual graph.  Its vertices are precisely the original mixed
faces and its edges retain the original shared BI edge.  Each mixed face
has exactly two BI edges and every such edge has its two actual incident
faces, so the graph is two-regular.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.N18.Lower.Classification.InnerDiskChains
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

theorem inner_iff_not_outer (v : Vertex P) :
    v∈P.innerSites ↔ v∉P.diagram.toPreparedCover.boundaryOwners := by
  simp [DiskCovering.N18.Lower.Classification.StrictInput.innerSites]

theorem inner_outer_ne {v b : Vertex P} (hv : v∈P.innerSites)
    (hb : b∈P.diagram.toPreparedCover.boundaryOwners) : v≠b := by
  rintro rfl
  exact (inner_iff_not_outer P v).1 hv hb

def IsBI (e : Sym2 (Vertex P)) : Prop :=
  ∃ v∈P.innerSites, ∃ b∈P.diagram.toPreparedCover.boundaryOwners, e=s(v,b)

def IsMixed (f : Face P) : Prop :=
  (∃ v∈f.val, v∈P.innerSites) ∧
    ∃ b∈f.val, b∈P.diagram.toPreparedCover.boundaryOwners

/-- On a mixed face this is exactly the BII case. -/
def IsBII (f : Face P) : Prop :=
  ∃ u∈f.val, ∃ v∈f.val, u≠v ∧ u∈P.innerSites ∧ v∈P.innerSites

abbrev MixedFace := {f : Face P // IsMixed P f}

def mixedGraph : SimpleGraph (MixedFace P) :=
  Geometry.FiniteComplex.FiniteLinkIncidence.localFaceGraph (IsBI P)
    (fun (f : MixedFace P) e => incident P f.val e)

theorem IsBI_pair (u v : Vertex P) : IsBI P s(u,v) ↔
    (u∈P.innerSites ∧ v∈P.diagram.toPreparedCover.boundaryOwners) ∨
    (v∈P.innerSites ∧ u∈P.diagram.toPreparedCover.boundaryOwners) := by
  constructor
  · rintro ⟨i,hi,b,hb,he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨hi,hb⟩
    · exact Or.inr ⟨hi,hb⟩
  · rintro (⟨hu,hv⟩ | ⟨hv,hu⟩)
    · exact ⟨u,hu,v,hv,rfl⟩
    · exact ⟨v,hv,u,hu,Sym2.eq_swap⟩

theorem IsBI_not_II {e : Sym2 (Vertex P)} (he : IsBI P e) :
    ¬∀ v, v∈e → v∈P.innerSites := by
  obtain ⟨v,hv,b,hb,rfl⟩ := he
  intro h
  exact (inner_iff_not_outer P b).1 (h b (by simp)) hb

theorem edge_at_inner_cases {v : Vertex P} {e : Sym2 (Vertex P)}
    (hv : v∈P.innerSites) (hve : v∈e) :
    IsBI P e ∨ ∀ w, w∈e → w∈P.innerSites := by
  obtain ⟨a,b⟩ := e
  rcases Sym2.mem_iff.mp hve with ha | hb
  · subst v
    by_cases hb : b∈P.diagram.toPreparedCover.boundaryOwners
    · exact Or.inl ⟨a,hv,b,hb,rfl⟩
    · right
      intro w hw
      rcases Sym2.mem_iff.mp hw with ha | hb'
      · subst w
        exact hv
      · subst w
        exact (inner_iff_not_outer P b).2 hb
  · subst v
    by_cases ha : a∈P.diagram.toPreparedCover.boundaryOwners
    · exact Or.inl ⟨b,hv,a,ha,Sym2.eq_swap⟩
    · right
      intro w hw
      rcases Sym2.mem_iff.mp hw with ha' | hb
      · subst w
        exact (inner_iff_not_outer P a).2 ha
      · subst w
        exact hv

theorem incident_endpoint (f : Face P) {e : Sym2 (Vertex P)}
    (he : incident P f e) {v : Vertex P} (hv : v∈e) : v∈f.val := by
  rw [← vertices_eq]
  exact (triangle P f).edge_endpoint_mem he hv

theorem IsMixed.not_III {f : Face P} (hf : IsMixed P f) : ¬III P f := by
  obtain ⟨b,hbf,hbo⟩ := hf.2
  intro hIII
  exact Finset.disjoint_left.mp hIII hbf hbo

theorem mixed_of_inner_not_III {f : Face P} {v : Vertex P}
    (hvf : v∈f.val) (hv : v∈P.innerSites) (hf : ¬III P f) : IsMixed P f := by
  refine ⟨⟨v,hvf,hv⟩,?_⟩
  by_contra! hnone
  exact hf (Finset.disjoint_left.mpr hnone)

theorem BI_incident_mixed {f : Face P} {e : Sym2 (Vertex P)}
    (he : IsBI P e) (hf : incident P f e) : IsMixed P f := by
  obtain ⟨v,hv,b,hb,rfl⟩ := he
  have hmem := ((pair_incident_iff P f v b).1 hf).2
  exact ⟨⟨v,hmem.1,hv⟩,⟨b,hmem.2,hb⟩⟩

theorem mixed_not_BII_inner_unique (f : MixedFace P) (hf : ¬IsBII P f.val)
    {u v : Vertex P} (hu : u∈f.val.val) (hv : v∈f.val.val)
    (hui : u∈P.innerSites) (hvi : v∈P.innerSites) : u=v := by
  by_contra hne
  exact hf ⟨u,hu,v,hv,hne,hui,hvi⟩

theorem mixed_BII_outer_unique (f : MixedFace P) (hf : IsBII P f.val) :
    ∃! b : Vertex P, b∈f.val.val ∧ b∈P.diagram.toPreparedCover.boundaryOwners := by
  obtain ⟨u,hu,v,hv,huv,hui,hvi⟩ := hf
  obtain ⟨b,hbf,hbo⟩ := f.property.2
  have huf := inner_outer_ne P hui hbo
  have hvf := inner_outer_ne P hvi hbo
  have hface := Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members f.val huv huf hvf hu hv hbf
  refine ⟨b,⟨hbf,hbo⟩,?_⟩
  intro q hq
  rw [hface] at hq
  rcases Finset.mem_insert.mp hq.1 with hqu | hqmem
  · subst q
    exact False.elim ((inner_iff_not_outer P u).1 hui hq.2)
  · rcases Finset.mem_insert.mp hqmem with hqv | hqmem
    · subst q
      exact False.elim ((inner_iff_not_outer P v).1 hvi hq.2)
    · exact Finset.mem_singleton.mp hqmem

theorem mixed_BBI_inner_unique (f : MixedFace P) (hf : ¬IsBII P f.val) :
    ∃! v : Vertex P, v∈f.val.val ∧ v∈P.innerSites := by
  obtain ⟨v,hvf,hvi⟩ := f.property.1
  exact ⟨v,⟨hvf,hvi⟩,fun u hu => mixed_not_BII_inner_unique P f hf
    hu.1 hvf hu.2 hvi⟩

theorem BBI_local_edge_BI (f : MixedFace P) (hf : ¬IsBII P f.val)
    {v : Vertex P} (hv : v∈P.innerSites) {e : Sym2 (Vertex P)}
    (hve : v∈e) (hfe : incident P f.val e) : IsBI P e := by
  obtain ⟨a,b⟩ := e
  have hmem := (pair_incident_iff P f.val a b).1 hfe
  rcases Sym2.mem_iff.mp hve with ha | hb
  · subst v
    have hb : b∈P.diagram.toPreparedCover.boundaryOwners := by
      by_contra hbo
      exact hmem.1 (mixed_not_BII_inner_unique P f hf hmem.2.1 hmem.2.2 hv
        ((inner_iff_not_outer P b).2 hbo))
    exact ⟨a,hv,b,hb,rfl⟩
  · subst v
    have ha : a∈P.diagram.toPreparedCover.boundaryOwners := by
      by_contra hao
      exact hmem.1 (mixed_not_BII_inner_unique P f hf hmem.2.1 hmem.2.2
        ((inner_iff_not_outer P a).2 hao) hv)
    exact ⟨b,hv,a,ha,Sym2.eq_swap⟩

theorem BI_incidence_two (e : Sym2 (Vertex P)) (he : IsBI P e)
    (hactual : ∃ f : Face P, incident P f e) :
    (Finset.univ.filter (fun f : Face P => incident P f e)).card=2 := by
  obtain ⟨v,hv,b,hb,rfl⟩ := he
  obtain ⟨f,hf⟩ := hactual
  have hadj : (graph P).Adj v b := by
    simpa only [SimpleGraph.mem_edgeSet] using incident_edge P f _ hf
  rw [edge_incidence P hadj,ite_eq_right (inner_pair_not_boundary P
    ((inner_iff_not_outer P v).1 hv) hadj.ne)]

theorem mixed_incidence_card (e : Sym2 (Vertex P)) (he : IsBI P e) :
    (Finset.univ.filter (fun f : MixedFace P => incident P f.val e)).card =
      (Finset.univ.filter (fun f : Face P => incident P f e)).card := by
  let s : Finset (MixedFace P) := Finset.univ.filter (fun f => incident P f.val e)
  have himage : s.image Subtype.val =
      Finset.univ.filter (fun f : Face P => incident P f e) := by
    ext f
    constructor
    · intro hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hg).2⟩
    · intro hf
      have hfe := (Finset.mem_filter.mp hf).2
      exact Finset.mem_image.mpr ⟨⟨f,BI_incident_mixed P he hfe⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfe⟩,rfl⟩
  have hcard := Finset.card_image_of_injective s (@Subtype.val_injective _ _)
  rw [himage] at hcard
  exact hcard.symm

theorem mixed_BI_edges_card (f : MixedFace P) :
    (Finset.univ.filter (fun e : Sym2 (Vertex P) =>
      IsBI P e ∧ incident P f.val e)).card=2 := by
  have hset : Finset.univ.filter (fun e : Sym2 (Vertex P) =>
      IsBI P e ∧ incident P f.val e) = (triangle P f.val).edges.filter (IsBI P) := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,incident]
    exact and_comm
  rw [hset]
  have h01 : f.val.labels 0≠f.val.labels 1 := f.val.labels.injective.ne (by decide)
  have h02 : f.val.labels 0≠f.val.labels 2 := f.val.labels.injective.ne (by decide)
  have h12 : f.val.labels 1≠f.val.labels 2 := f.val.labels.injective.ne (by decide)
  have hout : f.val.labels 0∈P.diagram.toPreparedCover.boundaryOwners ∨
      f.val.labels 1∈P.diagram.toPreparedCover.boundaryOwners ∨
      f.val.labels 2∈P.diagram.toPreparedCover.boundaryOwners := by
    obtain ⟨b,hbf,hbo⟩ := f.property.2
    rcases (f.val.mem_iff_labels b).1 hbf with rfl | rfl | rfl <;> tauto
  have hnotall : ¬(f.val.labels 0∈P.diagram.toPreparedCover.boundaryOwners ∧
      f.val.labels 1∈P.diagram.toPreparedCover.boundaryOwners ∧
      f.val.labels 2∈P.diagram.toPreparedCover.boundaryOwners) := by
    rintro ⟨h0,h1,h2⟩
    obtain ⟨v,hvf,hvi⟩ := f.property.1
    have hn := (inner_iff_not_outer P v).1 hvi
    rcases (f.val.mem_iff_labels v).1 hvf with rfl | rfl | rfl <;> contradiction
  by_cases h0 : f.val.labels 0∈P.diagram.toPreparedCover.boundaryOwners <;>
    by_cases h1 : f.val.labels 1∈P.diagram.toPreparedCover.boundaryOwners <;>
    by_cases h2 : f.val.labels 2∈P.diagram.toPreparedCover.boundaryOwners
  all_goals first | exact False.elim (by tauto) |
    simp [triangle,Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.edges,
      Finset.filter_insert,Finset.filter_singleton,
      IsBI_pair,DiskCovering.N18.Lower.Classification.StrictInput.innerSites,h0,h1,h2,
      h01,h02,h12,Ne.symm h01,Ne.symm h02]

theorem mixed_degree_two (f : MixedFace P) : (mixedGraph P).degree f=2 := by
  obtain ⟨e,d,hed,hset⟩ := Finset.card_eq_two.mp (mixed_BI_edges_card P f)
  have hlocal : ∀ a : Sym2 (Vertex P),
      (IsBI P a ∧ incident P f.val a) ↔ a=e ∨ a=d := by
    intro a
    have h : a∈Finset.univ.filter (fun a : Sym2 (Vertex P) =>
        IsBI P a ∧ incident P f.val a) ↔ a=e ∨ a=d := by
      rw [hset]
      simp
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using h
  have hneigh := Geometry.FiniteComplex.FiniteLinkIncidence.degree_add_two_eq_incidence_counts
    (IsBI P) (fun (f : MixedFace P) e => incident P f.val e) f e d hlocal
    (by
      intro g hgf hge hgd
      exact unique_face_of_two_edges P f.val g.val e d
        (fun h => hgf (Subtype.ext h).symm) hed
        ((hlocal e).2 (Or.inl rfl)).2 hge ((hlocal d).2 (Or.inr rfl)).2 hgd)
  have he := (hlocal e).2 (Or.inl rfl)
  have hd := (hlocal d).2 (Or.inr rfl)
  rw [mixed_incidence_card P e he.1,mixed_incidence_card P d hd.1,
    BI_incidence_two P e he.1 ⟨f.val,he.2⟩,
    BI_incidence_two P d hd.1 ⟨f.val,hd.2⟩] at hneigh
  change (mixedGraph P).degree f+2=2+2 at hneigh
  omega

theorem mixed_shared_edge_unique {f g : MixedFace P}
    (hfg : (mixedGraph P).Adj f g) :
    ∃! e : Sym2 (Vertex P), IsBI P e ∧ incident P f.val e ∧ incident P g.val e := by
  obtain ⟨hne,e,he,hfe,hge⟩ := hfg
  refine ⟨e,⟨he,hfe,hge⟩,?_⟩
  intro d hd
  by_contra hde
  exact unique_face_of_two_edges P f.val g.val d e
    (fun h => hne (Subtype.ext h)) hde hd.2.1 hd.2.2 hfe hge

end
end DiskCovering.N18.Lower.Classification.ActualDisk
