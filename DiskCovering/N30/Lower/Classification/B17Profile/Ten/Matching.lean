module

public import DiskCovering.N30.Lower.Classification.B17Profile.Ten.Tips
public import DiskCovering.N30.Lower.Classification.B17Profile.Path.Rim

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (shellTriangles)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16Profile.SixteenProfile.Shell
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- One outgoing rim edge is retained per tip. The other six matched edges
avoid both tips, including their incoming edges. -/
def plain : Finset (Fin P.size) := Finset.univ\(tips M P∪(tips M P).image (finRotate P.size).symm)
def matched : Finset (Fin P.size) := plain M P∪tips M P

theorem plain_iff (i : Fin P.size) : i∈plain M P ↔ i∉tips M P ∧ finRotate P.size i∉tips M P := by
  have image : i∈(tips M P).image (finRotate P.size).symm ↔ finRotate P.size i∈tips M P:=by
    constructor
    · rintro h; obtain ⟨j,hj,e⟩:=Finset.mem_image.mp h
      simpa only [←e,Equiv.apply_symm_apply] using hj
    · intro h
      exact Finset.mem_image.mpr ⟨_,h,(finRotate P.size).symm_apply_apply i⟩
  simp [plain,image]

theorem plain_disjoint : Disjoint (plain M P) (tips M P) :=
  Finset.disjoint_left.mpr (fun i h=>(plain_iff M P i).mp h |>.1)

theorem plain_card (H : TwoTips M P) (size : P.size=10) : (plain M P).card=6 := by
  let T:=tips M P
  have dis : Disjoint T (T.image (finRotate P.size).symm):=by
    apply Finset.disjoint_left.mpr
    intro i hi h
    obtain ⟨j,hj,back⟩:=Finset.mem_image.mp h
    have next : finRotate P.size i=j:=by rw [←back,Equiv.apply_symm_apply]
    have r:=rim_inside M P i
    have id:=H.separate_faces i hi j hj _ r.1 (next ▸ r.2)
    exact P.consecutive_ne M.diagram.normalizedCover i (congrArg P.vertex (id.trans next.symm))
  have hcard : (Finset.univ : Finset (Fin P.size)).card=10:=by rw [Finset.card_univ,Fintype.card_fin,size]
  change (Finset.univ\(T∪T.image (finRotate P.size).symm)).card=6
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_union_of_disjoint dis,
    Finset.card_image_of_injective _ (finRotate P.size).symm.injective,hcard]
  change 10-((tips M P).card+(tips M P).card)=6
  rw [H.count]

private theorem edge_in_tip (k : ℕ) (hk : k=10) :
    ∀ i j : Fin k,i∈tripleVertices k j → finRotate k i∈tripleVertices k j →
      i=j ∨ finRotate k i=j := by subst k; decide +kernel

theorem plain_not_shell (H : TwoTips M P) (hall : originalBlock M.root=interiorSites M.diagram.center)
    (size : P.size=10) {i : Fin P.size} (hi : i∈plain M P) : P.insideFace i∉shellTriangles M.diagram := by
  intro h
  rw [←H.shell_faces] at h
  obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp h
  have L:=labels M P hall (Or.inl size) hj (P.insideFace j) (fun _ hx=>by change _∈interiorSites M.diagram.center; rw [←hall]; exact P.inside_subset j hx) (rim_inside M P j).1
  rw [eq] at L
  have inT (s : Fin P.size) (hs : P.vertex s∈(P.insideFace i).val) : s∈tripleVertices P.size j:=by
    rw [←L] at hs
    obtain ⟨t,ht,e⟩:=Finset.mem_image.mp hs
    exact P.vertex.injective e ▸ ht
  have r:=rim_inside M P i
  have a:=(plain_iff M P i).mp hi
  rcases edge_in_tip P.size size i j (inT i r.1) (inT _ r.2) with e|e
  · exact a.1 (e.symm ▸ hj)
  · exact a.2 (e.symm ▸ hj)

theorem nonpure_incidence (hall : originalBlock M.root=interiorSites M.diagram.center)
    {i : Fin P.size} (outside : P.insideFace i∉shellTriangles M.diagram) :
    ((P.insideFace i).val∩deepSites M.diagram.center).card=1 ∧
    (P.insideFace i).val∩shellSites M.diagram.center={P.vertex i,P.vertex (finRotate P.size i)} := by
  let D:=M.diagram
  let f:=P.insideFace i
  obtain ⟨z,zf,af,bf,ab,bz,az,_⟩:=directed_edge_owners D.normalizedCover f (P.inside_edge i)
  have eq:=face_vertices_of_three D.normalizedCover f ab az bz af bf zf
  have sa:=(Finset.mem_inter.mp (P.vertex_mem i)).2
  have sb:=(Finset.mem_inter.mp (P.vertex_mem (finRotate P.size i))).2
  have zs : z∉shellSites D.center:=by
    intro s
    apply outside
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change f.val⊆shellSites D.center
    rw [eq,Finset.insert_subset_iff,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨sa,sb,s⟩
  have zd : z∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨hall ▸ P.inside_subset i zf,zs⟩
  have na : P.vertex i∉deepSites D.center:=fun d=>(Finset.mem_sdiff.mp d).2 sa
  have nb : P.vertex (finRotate P.size i)∉deepSites D.center:=fun d=>(Finset.mem_sdiff.mp d).2 sb
  have h1 : f.val∩deepSites M.diagram.center={z}:=by
    ext x; rw [eq]; dsimp only [D] at na nb zd
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|rfl,hx⟩
      · exact False.elim (na hx)
      · exact False.elim (nb hx)
      · rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl),zd⟩
  have h2 : f.val∩shellSites M.diagram.center={P.vertex i,P.vertex (finRotate P.size i)}:=by
    ext x; rw [eq]; dsimp only [D] at sa sb zs
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|rfl,hx⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (zs hx)
    · rintro (rfl|rfl)
      · exact ⟨Or.inl rfl,sa⟩
      · exact ⟨Or.inr (Or.inl rfl),sb⟩
  exact ⟨by rw [h1,Finset.card_singleton],h2⟩

theorem plain_incidence (H : TwoTips M P) (hall : originalBlock M.root=interiorSites M.diagram.center)
    (size : P.size=10) {i : Fin P.size} (hi : i∈plain M P) :
    ((P.insideFace i).val∩deepSites M.diagram.center).card=1 ∧
    (P.insideFace i).val∩shellSites M.diagram.center={P.vertex i,P.vertex (finRotate P.size i)} :=
  nonpure_incidence M P hall (plain_not_shell M P H hall size hi)

theorem matched_inj (H : TwoTips M P) (hall : originalBlock M.root=interiorSites M.diagram.center)
    (size : P.size=10) : Set.InjOn P.insideFace (matched M P) := by
  have ear {i : Fin P.size} (hi : i∈tips M P) : P.insideFace i∈shellTriangles M.diagram:=by
    rw [←H.shell_faces]; exact Finset.mem_image_of_mem _ hi
  intro i hi j hj eq
  rcases Finset.mem_union.mp hi with ai|ei <;> rcases Finset.mem_union.mp hj with aj|ej
  · have pi:=(plain_incidence M P H hall size ai).2
    have pj:=(plain_incidence M P H hall size aj).2
    rw [eq,pj] at pi
    have a : P.vertex i∈({P.vertex j,P.vertex (finRotate P.size j)} : Finset _):=by rw [pi]; simp
    have b : P.vertex (finRotate P.size i)∈({P.vertex j,P.vertex (finRotate P.size j)} : Finset _):=by rw [pi]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at a b
    rcases a with l|l
    · exact P.vertex.injective l
    rcases b with r|r
    · have side:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem P i
      rw [l,r] at side
      exact False.elim (rim_no_reverse (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem P j) side)
    · exact (finRotate P.size).injective (P.vertex.injective r)
  · exact (plain_not_shell M P H hall size ai (eq.symm ▸ ear ej)).elim
  · exact (plain_not_shell M P H hall size aj (eq ▸ ear ei)).elim
  · exact H.separate_faces i ei j ej (P.insideFace j) (eq ▸ (rim_inside M P i).1) (rim_inside M P j).1

end
end DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile
