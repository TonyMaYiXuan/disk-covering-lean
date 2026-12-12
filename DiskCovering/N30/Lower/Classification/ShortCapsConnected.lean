module

public import DiskCovering.N30.Lower.Classification.ShortCapsFaceLinks

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Any nonempty subfamily closed under crossing a true two-sided edge contains the
face of each original outer edge. This applies to the full Voronoi disk without
postulating connectedness of a supplied face-dual graph. -/
private theorem closed_family_edge (S : Finset D.Face) (hS : S.Nonempty)
    (hc : ∀ f∈S, ∀ g, FaceLink D f g → g∈S) (i : Fin D.B) :
    outerPair D i∈rimOf D S := by
  have only_outer (e : Fin D.m × Fin D.m) (he : e∈rimOf D S) : ∃ j,e=outerPair D j := by
    obtain ⟨he',hn⟩ := Finset.mem_filter.mp he
    obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he'
    have h : e∈rimOf D (Finset.univ : Finset D.Face) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,hef⟩,?_⟩
      intro hg
      obtain ⟨g,_,heg⟩ := Finset.mem_biUnion.mp hg
      exact hn (Finset.mem_biUnion.mpr ⟨g,hc f hf g ⟨e,hef,heg⟩,heg⟩)
    rw [rimOf,(diagram_faces D).1] at h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    exact ⟨j,hj.symm⟩
  by_contra hn
  have hi : (Finset.univ.erase i).card<D.B := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    have := i.isLt
    omega
  apply hS.ne_empty (proper_outer_empty D S (Finset.univ.erase i) hi ?_)
  intro e he
  obtain ⟨j,hj⟩ := only_outer _ he
  refine ⟨j,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,hj⟩
  rintro rfl
  exact hn (hj ▸ he)

theorem face_partition (S : Finset D.Face)
    (hc : ∀ f∈S, ∀ g, FaceLink D f g → g∈S) (hs : S.Nonempty) : S=Finset.univ := by
  have hB : 7 ≤ D.B := D.boundary.seven_le_count D.normalizedCover D.rho_half
  let i : Fin D.B := ⟨0, lt_of_lt_of_le (by decide : 0 < 7) hB⟩
  let T := Finset.univ \ S
  by_contra hproper
  have hT : T.Nonempty := by
    obtain ⟨g,_,hg⟩ := Finset.not_subset.mp (show ¬Finset.univ⊆S by intro h; exact hproper (Finset.eq_univ_of_forall (fun f=>h (Finset.mem_univ f))))
    exact ⟨g,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hg⟩⟩
  have hcT (g : D.Face) (hg : g∈T) (f : D.Face) (hgf : FaceLink D g f) : f∈T :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hf => (Finset.mem_sdiff.mp hg).2
      (hc f hf g (faceLink_symm D hgf))⟩
  have hSedge := closed_family_edge D S hs hc i
  have hTedge := closed_family_edge D T hT hcT i
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hSedge).1
  obtain ⟨g,hg,heg⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hTedge).1
  have eq := directed_edge_unique D.normalizedCover f g _ hef heg
  exact (Finset.mem_sdiff.mp hg).2 (eq ▸ hf)

private theorem site_face (x : InteriorVertex D.center) : ∃ f : D.Face,x.val∈f.val := by
  have deg := interior_degree_at_least_four D.normalizedCover D.prepared.private_points x.val
    (Finset.mem_sdiff.mp x.property).2
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0<(neighbors D.center x.val).card)
  obtain ⟨f,hf,_⟩ := neighbor_has_face D.normalizedCover (Finset.mem_sdiff.mp x.property).2 hu
  exact ⟨f,hf⟩

/-- Every pure owner triangle adjoins a mixed face. Once a pure triangle touches
a mixed face its genuine inner chord is its sole internal edge. -/
theorem owner_touch_mixed (span : MixedSpan D) (x : InteriorVertex D.center)
    (f : D.Face) (hO : IsOwnerFace D f) :
    ∃ g, FaceLink D f g ∧ ¬IsOwnerFace D g := by
  let S := Finset.univ.filter (fun t : D.Face=>¬IsOwnerFace D t ∨
    (∃ g, FaceLink D t g ∧ ¬IsOwnerFace D g))
  have closed (u : D.Face) (hu : u∈S) (v : D.Face) (e : FaceLink D u v) : v∈S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_cases ho : IsOwnerFace D u
    · obtain ⟨t,et,mt⟩ := ((Finset.mem_filter.mp hu).2).resolve_left (not_not_intro ho)
      have eq := owner_face_one_neighbor D span mt ho et e
      exact Or.inl (eq ▸ mt)
    · exact Or.inr ⟨u,faceLink_symm D e,ho⟩
  obtain ⟨t,hxt⟩ := site_face D x
  have mt : ¬IsOwnerFace D t := fun h=>(Finset.mem_sdiff.mp x.property).2 (h hxt)
  have hall := face_partition D S closed ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl mt⟩⟩
  have hf : f∈S := by rw [hall]; exact Finset.mem_univ _
  exact ((Finset.mem_filter.mp hf).2).resolve_left (not_not_intro hO)

/-- The original graph induced on all nonowners is connected at sixteen owners.
The argument fills the face family of one component, absorbing the pure outer ears;
the original outer cycle and strict face areas force that filling to be the whole disk. -/
theorem connected_of_mixed_span (span : MixedSpan D)
    (x y : InteriorVertex D.center) : Relation.ReflTransGen (adj D.center) x y := by
  let Reach := fun z : InteriorVertex D.center => Relation.ReflTransGen (adj D.center) x z
  let touchC := fun f : D.Face => ∃ z : InteriorVertex D.center,z.val∈f.val ∧ Reach z
  let S := Finset.univ.filter (fun f : D.Face => touchC f ∨
    (IsOwnerFace D f ∧ ∃ g, FaceLink D f g ∧ touchC g))
  have not_pure (f : D.Face) (hf : touchC f) : ¬IsOwnerFace D f := by
    obtain ⟨z,hz,_⟩ := hf
    exact fun h=>(Finset.mem_sdiff.mp z.property).2 (h hz)
  have go (f : D.Face) (hf : touchC f) (z : InteriorVertex D.center) (hz : z.val∈f.val) : Reach z := by
    obtain ⟨u,hu,hh⟩ := hf
    by_cases he : u=z
    · exact he ▸ hh
    exact hh.tail (original_pair D (fun h=>he (Subtype.ext h)) hu hz)
  have closed (f : D.Face) (hf : f∈S) (g : D.Face) (hfg : FaceLink D f g) : g∈S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases (Finset.mem_filter.mp hf).2 with hf | ⟨ho,t,hft,ht⟩
    · by_cases hO : IsOwnerFace D g
      · exact Or.inr ⟨hO,f,faceLink_symm D hfg,hf⟩
      · obtain ⟨z,hz,hzf,hzg⟩ := shared_nonowner D span (not_pure f hf) hO hfg
        exact Or.inl ⟨⟨z,hz⟩,hzg,go f hf ⟨z,hz⟩ hzf⟩
    · have eq := owner_face_one_neighbor D span (not_pure t ht) ho hft hfg
      exact Or.inl (eq ▸ ht)
  obtain ⟨f,hxf⟩ := site_face D x
  have hall := face_partition D S closed ⟨f,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Or.inl ⟨x,hxf,Relation.ReflTransGen.refl⟩⟩⟩
  obtain ⟨g,hyg⟩ := site_face D y
  have hg : g∈S := by rw [hall]; exact Finset.mem_univ _
  rcases (Finset.mem_filter.mp hg).2 with h | ⟨ho,_⟩
  · exact go g h y hyg
  · exact ((Finset.mem_sdiff.mp y.property).2 (ho hyg)).elim

theorem nonowner_connected_sixteen (h16 : D.B=16) (hU : D.rho<upperRadius)
    (x y : InteriorVertex D.center) : Relation.ReflTransGen (adj D.center) x y :=
  connected_of_mixed_span D (mixed_span_sixteen D h16 hU) x y

theorem nonowner_connected_seventeen (h17 : D.B=17) (hN : D.m≤30) (hU : D.rho<upperRadius)
    (x y : InteriorVertex D.center) : Relation.ReflTransGen (adj D.center) x y :=
  connected_of_mixed_span D (mixed_span_seventeen D h17 hN hU) x y

end
end DiskCovering.N30.Lower.Classification.ShortCaps
