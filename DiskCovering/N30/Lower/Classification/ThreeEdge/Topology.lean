module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.Count
public import DiskCovering.N30.Lower.Classification.B16Profile.ShellChord

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile
open DiskCovering.N30.Lower.Classification.ShortSeparator hiding Bridge no_jump short_span endpoint_angle
open DiskCovering.N30.Lower.Classification.ShortCaps hiding capChain capFaces coefficients insideSites cap_edge inside_star two_inside_count
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (B : Data M.diagram.center (originalBlock M.root))

theorem exposed (whole : originalBlock M.root=Q M.diagram) (e : Edge M.diagram.center)
    (inside : e.val⊆Q M.diagram) (f : M.diagram.Face) (fe : touch f e) (outer : ¬f.val⊆Q M.diagram) :
    ∃ t : Fin B.size,e.val={B.vertex t,B.vertex (finRotate B.size t)} := by
  let D:=M.diagram
  have sub : e.val⊆f.val∩Q D:=fun x hx=>Finset.mem_inter.mpr ⟨fe hx,inside hx⟩
  have lo:=Finset.card_le_card sub
  have up:=Finset.card_le_card (Finset.inter_subset_left (s₁:=f.val) (s₂:=Q D))
  have n3 : (f.val∩Q D).card≠3:=by
    intro yes
    exact outer ((core_iff D f).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩))
  have ec:=e.card
  have fc:=f.card
  have count : (f.val∩Q D).card=2:=by omega
  have equal:=Finset.eq_of_subset_of_card_le sub (show (f.val∩Q D).card≤e.val.card by omega)
  obtain ⟨t,rfl⟩:=(two_iff_rim M B whole f).mp (whole.symm ▸ count)
  refine ⟨t,equal.trans ?_⟩
  have op : B.support t∉Q D:=fun h=>mem_interiorSites.mp h (B.support_outer _)
  have v (j : Fin B.size) : B.vertex j∈Q D:=whole ▸ (Finset.mem_inter.mp (B.vertex_mem j)).1
  ext x
  simp only [B.outside_vertices,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hh,hq⟩
    rcases hh with y|y|y
    · exact Or.inl y
    · exact Or.inr y
    · exact (op (y ▸ hq)).elim
  · rintro (rfl|rfl)
    · exact ⟨Or.inl rfl,v _⟩
    · exact ⟨Or.inr (Or.inl rfl),v _⟩

theorem interior_chain {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {a : Fin D.B} {k : ℕ}
    (P : Cut D a (path D a k)) (e : Edge D.center) (sub : e.val⊆Q D) :
    capChain D P e=atom (edgeOfAdjacent P.middle.symm) e := by
  have o : arcChain D a k e=0:=outer_zero D (sub (e.labels_mem 0)) (e.labels_mem 0)
  have left : e≠edgeOfAdjacent P.left.symm:=by
    intro he; exact out D a (sub (by rw [he]; simp [edgeOfAdjacent]))
  have right : e≠edgeOfAdjacent P.right.symm:=by
    intro he; exact out D (path D a k) (sub (by rw [he]; simp [edgeOfAdjacent]))
  simp only [capChain,Pi.add_apply,o,atom,ite_eq_right left,ite_eq_right right,zero_add,add_zero]

private theorem not_boundary_of_face_sum {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {p s : Fin D.m} (adj : VoronoiAdjacent D.center p s) (w : D.Face→ZMod 2)
    (limit : ∀ e,edgeCoefficient w e=atom (edgeOfAdjacent adj) e) : False := by
  have eq : (∑ f,w f • faceBoundary f)=atom (edgeOfAdjacent adj):=by
    funext e
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,edgeCoefficient] using limit e
  let I:=(DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence (@DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src D.m D.center) DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin
  have z : I (∑ f,w f • faceBoundary f)=0:=by
    simp only [map_sum,map_smul,show ∀ f : D.Face,I (faceBoundary f)=0 from faceBoundary_closed D.normalizedCover,
      smul_zero,Finset.sum_const_zero]
  rw [eq] at z
  change (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin (atom (edgeOfAdjacent adj))=0 at z
  rw [incidence_atom] at z
  have atp:=congrFun z p
  simp [endpoint,adj.1] at atp

/-- Restrict the cap filling to the original inner block. If no nonendpoint rim
vertex occurred on the cap side, the boundary of this restriction would consist of
the single chord. The incidence of that edge at either endpoint is nonzero. -/
theorem hits_rim (whole : originalBlock M.root=Q M.diagram) {a : Fin M.diagram.B} {k : ℕ}
    (P : Cut M.diagram a (path M.diagram a k))
    (internal : ∀ t : Fin B.size,({P.s,P.p}:Finset _)≠{B.vertex t,B.vertex (finRotate B.size t)}) :
    ∃ t : Fin B.size,B.vertex t∈insideSites M.diagram P := by
  let D:=M.diagram
  let chord:=edgeOfAdjacent P.middle.symm
  let coef:=coefficients D P
  let w:=fun f : D.Face=>if f.val⊆Q D then coef f else 0
  by_contra! none
  apply not_boundary_of_face_sum D P.middle.symm w
  intro e
  by_cases eq : e.val⊆Q D
  · by_cases external : ∃ g : D.Face,touch g e ∧ ¬g.val⊆Q D
    · obtain ⟨g,ge,go⟩:=external
      obtain ⟨t,hpair⟩:=exposed M B whole e eq g ge go
      have ne : e≠chord:=fun hh=>internal t (by rw [hh] at hpair; simpa [chord,edgeOfAdjacent] using hpair)
      have proper : ¬e.val⊆{P.s,P.p}:=by
        intro sub
        apply ne
        apply Subtype.ext
        exact Finset.eq_of_subset_of_card_le sub (Finset.card_le_two.trans (by rw [e.card]))
      obtain ⟨x,xe,xout⟩:=Finset.not_subset.mp proper
      obtain ⟨xs,xp⟩:=(by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using xout : x≠P.s ∧ x≠P.p)
      have name : ∃ j : Fin B.size,B.vertex j=x:=by
        rw [hpair,Finset.mem_insert,Finset.mem_singleton] at xe
        exact xe.elim (fun h=>⟨t,h.symm⟩) (fun h=>⟨_,h.symm⟩)
      obtain ⟨j,rfl⟩:=name
      have zero (f : D.Face) (he : touch f e) : coef f=0:=by
        by_contra nz
        exact none j (Finset.mem_filter.mpr ⟨eq xe,xp,xs,f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩,he xe⟩)
      rw [edgeCoefficient_eq_filter,show atom chord e=0 from ite_eq_right ne]
      apply Finset.sum_eq_zero
      intro f hf
      simp only [w,zero f (Finset.mem_filter.mp hf).2,ite_self]
    · have ids (f : D.Face) (hf : touch f e) : w f=coef f:=
        ite_eq_left (by by_contra h; exact external ⟨f,hf,h⟩)
      calc
        edgeCoefficient w e = edgeCoefficient coef e := by
          simp only [edgeCoefficient_eq_filter]
          exact Finset.sum_congr rfl (fun f hf=>ids f (Finset.mem_filter.mp hf).2)
        _ = _ := (cap_edge D P e).trans (interior_chain D P e eq)
  · have ne : e≠chord:=by
      intro h; apply eq; rw [h]; exact Finset.insert_subset_iff.mpr
        ⟨P.s_inside,Finset.singleton_subset_iff.mpr P.p_inside⟩
    rw [edgeCoefficient_eq_filter,show atom chord e=0 from ite_eq_right ne]
    apply Finset.sum_eq_zero
    intro f hf
    exact ite_eq_right (fun sub=>eq (((Finset.mem_filter.mp hf).2).trans sub))

end
end DiskCovering.N30.Lower.Classification.ThreeEdge
