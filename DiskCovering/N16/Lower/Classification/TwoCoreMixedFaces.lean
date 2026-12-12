module

public import DiskCovering.N16.Lower.Classification.TwoCoreInnerEdges
public import DiskCovering.N16.Lower.Classification.TwoCoreCoreSupport

@[expose] public section

/-! Every actual BII face is one of the selected core-edge support faces,
with the original row and witness of the supplied two-core input. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical

noncomputable section

/-- An actual non-III face and an actual III face on the same inner edge
have opposite orientations. -/
theorem twoCore_outer_face_inner_edge_on_boundary (ρ : ℝ) (s : TwoCoreInput ρ)
    (g : VoronoiFace s.centers) (hg : g ∉ innerVoronoiFaces s.centers)
    (u v : Fin 16) (hu : s.B ≤ u.val) (hv : s.B ≤ v.val) (hne : u ≠ v)
    (hug : u ∈ g.val) (hvg : v ∈ g.val) :
    (u,v) ∈ actualDirectedBoundary (innerVoronoiFaces s.centers) ∨
      (v,u) ∈ actualDirectedBoundary (innerVoronoiFaces s.centers) := by
  classical
  have hadj : (actualLinkSkeleton s.centers).Adj u v := by
    apply g.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton s.centers)
      (g.linkTriangle_valid s.general_position.no_three) hne
    · simpa only [g.linkTriangle_vertices] using hug
    · simpa only [g.linkTriangle_vertices] using hvg
  obtain ⟨f,hf,huf,hvf⟩ := twoCore_inner_edge_has_III ρ s u v hu hv hadj
  have hfg : f ≠ g := by intro h; apply hg; simpa [←h] using hf
  have hfdir := (f.positive_edge_iff_pair (u,v) hne).mpr ⟨huf,hvf⟩
  have hgdir := (g.positive_edge_iff_pair (u,v) hne).mpr ⟨hug,hvg⟩
  rcases hfdir with hfuv | hfvu
  · have hgvu : (v,u) ∈ g.positiveEdges := by
      rcases hgdir with hguv | hgvu
      · exact False.elim (hfg (positive_actual_edge_unique s.general_position.distinct
          s.general_position.no_three s.general_position.no_four
          s.general_position.no_boundary_triple f g (u,v) hfuv hguv))
      · exact hgvu
    left
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨f,hf,hfuv⟩,?_⟩
    intro hr
    obtain ⟨q,hq,hqvu⟩ := Finset.mem_biUnion.mp hr
    have hqg := positive_actual_edge_unique s.general_position.distinct
      s.general_position.no_three s.general_position.no_four
      s.general_position.no_boundary_triple q g (v,u) hqvu hgvu
    exact hg (by simpa [hqg] using hq)
  · have hguv : (u,v) ∈ g.positiveEdges := by
      rcases hgdir with hguv | hgvu
      · exact hguv
      · exact False.elim (hfg (positive_actual_edge_unique s.general_position.distinct
          s.general_position.no_three s.general_position.no_four
          s.general_position.no_boundary_triple f g (v,u) hfvu hgvu))
    right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨f,hf,hfvu⟩,?_⟩
    intro hr
    obtain ⟨q,hq,hquv⟩ := Finset.mem_biUnion.mp hr
    have hqg := positive_actual_edge_unique s.general_position.distinct
      s.general_position.no_three s.general_position.no_four
      s.general_position.no_boundary_triple q g (u,v) hquv hguv
    exact hg (by simpa [hqg] using hq)

/-- Therefore the two inner sites of any actual BII face are consecutive
on the input's own four/five-site core circle. -/
theorem twoCore_outer_face_inner_edge_on_ring (ρ : ℝ) (s : TwoCoreInput ρ)
    (n : ℕ) (hn : n = s.I)
    (g : VoronoiFace s.centers) (hg : g ∉ innerVoronoiFaces s.centers)
    (u v : Fin 16) (hu : s.B ≤ u.val) (hv : s.B ≤ v.val) (hne : u ≠ v)
    (hug : u ∈ g.val) (hvg : v ∈ g.val) :
    ∃ i : Fin n, ({u,v} : Finset (Fin 16)) =
      {twoCoreInnerSite ρ s n hn i,twoCoreInnerSite ρ s n hn (next i)} := by
  classical
  subst n
  let site := twoCoreInnerSite ρ s s.I rfl
  let E := actualDirectedBoundary (innerVoronoiFaces s.centers)
  have he := twoCore_outer_face_inner_edge_on_boundary ρ s g hg u v hu hv hne hug hvg
  change (u,v) ∈ E ∨ (v,u) ∈ E at he
  obtain ⟨m,hm,hring⟩ := twoCore_actual_core_ring_winding ρ s
  subst m
  have hr : E = Finset.univ.image (fun i : Fin s.I => (site i,site (finRotate s.I i))) ∨
      E = Finset.univ.image (fun i : Fin s.I => (site (finRotate s.I i),site i)) := by
    rcases hring with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hnxt (i : Fin s.I) : next i = finRotate s.I i := by
    apply Fin.ext
    simpa [next] using (finRotate_val i).symm
  have hpair (x y : Fin 16) (hx : (x,y) ∈ E) :
      ∃ i : Fin s.I, ({x,y} : Finset (Fin 16)) = {site i,site (next i)} := by
    rcases hr with hr | hr
    · rw [hr] at hx
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
      have h1 : site i = x := congrArg Prod.fst hi
      have h2 : site (finRotate s.I i) = y := congrArg Prod.snd hi
      refine ⟨i,?_⟩
      rw [hnxt i,h1,h2]
    · rw [hr] at hx
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
      have h1 : site (finRotate s.I i) = x := congrArg Prod.fst hi
      have h2 : site i = y := congrArg Prod.snd hi
      refine ⟨i,?_⟩
      rw [hnxt i,h1,h2]
      exact Finset.pair_comm x y
  rcases he with he | he
  · exact hpair u v he
  · obtain ⟨i,hi⟩ := hpair v u he
    exact ⟨i,by simpa [Finset.pair_comm] using hi⟩

/-- There is only one non-III actual face at an actual inner edge. -/
theorem twoCore_outer_face_unique_on_inner_edge (ρ : ℝ) (s : TwoCoreInput ρ)
    (u v : Fin 16) (hu : s.B ≤ u.val) (hv : s.B ≤ v.val) (hne : u ≠ v)
    (g h : VoronoiFace s.centers)
    (hg : g ∉ innerVoronoiFaces s.centers) (hh : h ∉ innerVoronoiFaces s.centers)
    (hug : u ∈ g.val) (hvg : v ∈ g.val) (huh : u ∈ h.val) (hvh : v ∈ h.val) :
    g = h := by
  classical
  have hadj : (actualLinkSkeleton s.centers).Adj u v := by
    apply g.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton s.centers)
      (g.linkTriangle_valid s.general_position.no_three) hne
    · simpa only [g.linkTriangle_vertices] using hug
    · simpa only [g.linkTriangle_vertices] using hvg
  obtain ⟨f,hf,huf,hvf⟩ := twoCore_inner_edge_has_III ρ s u v hu hv hadj
  have hfg : f ≠ g := by intro he; apply hg; simpa [←he] using hf
  have hfh : f ≠ h := by intro he; apply hh; simpa [←he] using hf
  have hfdir := (f.positive_edge_iff_pair (u,v) hne).mpr ⟨huf,hvf⟩
  have hgdir := (g.positive_edge_iff_pair (u,v) hne).mpr ⟨hug,hvg⟩
  have hhdir := (h.positive_edge_iff_pair (u,v) hne).mpr ⟨huh,hvh⟩
  rcases hfdir with hfuv | hfvu
  · have hgvu : (v,u) ∈ g.positiveEdges := by
      rcases hgdir with hg' | hg'
      · exact False.elim (hfg (positive_actual_edge_unique s.general_position.distinct
          s.general_position.no_three s.general_position.no_four
          s.general_position.no_boundary_triple f g (u,v) hfuv hg'))
      · exact hg'
    have hhvu : (v,u) ∈ h.positiveEdges := by
      rcases hhdir with hh' | hh'
      · exact False.elim (hfh (positive_actual_edge_unique s.general_position.distinct
          s.general_position.no_three s.general_position.no_four
          s.general_position.no_boundary_triple f h (u,v) hfuv hh'))
      · exact hh'
    exact positive_actual_edge_unique s.general_position.distinct s.general_position.no_three
      s.general_position.no_four s.general_position.no_boundary_triple g h (v,u) hgvu hhvu
  · have hguv : (u,v) ∈ g.positiveEdges := by
      rcases hgdir with hg' | hg'
      · exact hg'
      · exact False.elim (hfg (positive_actual_edge_unique s.general_position.distinct
          s.general_position.no_three s.general_position.no_four
          s.general_position.no_boundary_triple f g (v,u) hfvu hg'))
    have hhuv : (u,v) ∈ h.positiveEdges := by
      rcases hhdir with hh' | hh'
      · exact hh'
      · exact False.elim (hfh (positive_actual_edge_unique s.general_position.distinct
          s.general_position.no_three s.general_position.no_four
          s.general_position.no_boundary_triple f h (v,u) hfvu hh'))
    exact positive_actual_edge_unique s.general_position.distinct s.general_position.no_three
      s.general_position.no_four s.general_position.no_boundary_triple g h (u,v) hguv hhuv

/-- Different supported core edges retain different original face rows. -/
theorem twoCore_supported_face_injective (ρ : ℝ) (s : TwoCoreInput ρ)
    (n : ℕ) (hn : n = s.I) (cy : TwoCoreSupportedCycle ρ s n hn)
    (hsupport : Function.Injective cy.cycle.support) : Function.Injective cy.face := by
  intro i j hij
  have hi : (cy.cycle.support i).val < s.B :=
    lt_of_lt_of_le (cy.cycle.support i).isLt (le_of_eq cy.boundary_eq)
  have hinner (k : Fin n) : s.B ≤ (twoCoreInnerSite ρ s n hn k).val :=
    (s.inner_order (Fin.cast hn k)).property
  have hmem : (cy.cycle.support i).val ∈ faceVertices (s.faces.get (cy.face j)) := by
    rw [←hij,cy.face_eq i]
    simp
  rw [cy.face_eq j] at hmem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  have he : (cy.cycle.support i).val = (cy.cycle.support j).val := by
    rcases hmem with h | h | h
    · exact h
    · have := hinner j; omega
    · have := hinner (next j); omega
  exact hsupport (Fin.ext he)

/-- Each genuine BII face is exactly one of the previously selected core
support faces; the index returned is the same index used by its witness. -/
theorem twoCore_BII_face_is_selected (ρ : ℝ) (s : TwoCoreInput ρ)
    (n : ℕ) (hn : n = s.I) (cy : TwoCoreSupportedCycle ρ s n hn)
    (g : VoronoiFace s.centers) (b u v : Fin 16)
    (hb : b.val < s.B) (hu : s.B ≤ u.val) (hv : s.B ≤ v.val) (hne : u ≠ v)
    (hbg : b ∈ g.val) (hug : u ∈ g.val) (hvg : v ∈ g.val) :
    ∃ i : Fin n, g.val = rowSites (s.faces.get (cy.face i)) ∧
      ({u,v} : Finset (Fin 16)) =
        {twoCoreInnerSite ρ s n hn i,twoCoreInnerSite ρ s n hn (next i)} := by
  classical
  have hg : g ∉ innerVoronoiFaces s.centers := by
    intro hg
    exact ((Finset.mem_filter.mp hg).2 b hbg) ((s.boundary_owners b).mpr hb)
  obtain ⟨i,hpair⟩ := twoCore_outer_face_inner_edge_on_ring ρ s n hn g hg
    u v hu hv hne hug hvg
  let row := s.faces.get (cy.face i)
  have hrow : ActualFace s.centers row :=
    (s.faces_complete row).mp (List.get_mem s.faces (cy.face i))
  have hcanon := s.faces_canonical row (List.get_mem s.faces (cy.face i))
  let f : VoronoiFace s.centers := ⟨rowSites row,actualFace_sites_mem hrow⟩
  have hmem (x : Fin 16) : x ∈ f.val ↔ x.val ∈ faceVertices row :=
    rowSites_mem_iff row (by omega) (by omega) hcanon.2.2 x
  let b' : Fin 16 := ⟨(cy.cycle.support i).val, by
    exact lt_of_lt_of_le (cy.cycle.support i).isLt
      ((le_of_eq cy.boundary_eq).trans s.boundary_le)⟩
  have hb' : b'.val < s.B := by
    exact lt_of_lt_of_le (cy.cycle.support i).isLt (le_of_eq cy.boundary_eq)
  have hb'f : b' ∈ f.val := by
    apply (hmem b').mpr
    change b'.val ∈ faceVertices (s.faces.get (cy.face i))
    rw [cy.face_eq i]
    simp [b']
  have hf : f ∉ innerVoronoiFaces s.centers := by
    intro hf
    exact ((Finset.mem_filter.mp hf).2 b' hb'f) ((s.boundary_owners b').mpr hb')
  have hsub : ({twoCoreInnerSite ρ s n hn i,
        twoCoreInnerSite ρ s n hn (next i)} : Finset (Fin 16)).image Fin.val ⊆
      faceVertices row := by
    change _ ⊆ faceVertices (s.faces.get (cy.face i))
    rw [cy.face_eq i]
    simp
  have huf : u ∈ f.val := by
    apply (hmem u).mpr
    apply hsub
    apply Finset.mem_image.mpr
    refine ⟨u,?_,rfl⟩
    rw [←hpair]
    simp
  have hvf : v ∈ f.val := by
    apply (hmem v).mpr
    apply hsub
    apply Finset.mem_image.mpr
    refine ⟨v,?_,rfl⟩
    rw [←hpair]
    simp
  have hgf := twoCore_outer_face_unique_on_inner_edge ρ s u v hu hv hne
    g f hg hf hug hvg huf hvf
  exact ⟨i,congrArg Subtype.val hgf,hpair⟩

/-- The same fact as an index equality in the original face table.  Thus
downstream code consumes the original `s.witness`, not a reconstructed one. -/
theorem twoCore_BII_row_is_selected (ρ : ℝ) (s : TwoCoreInput ρ)
    (n : ℕ) (hn : n = s.I) (cy : TwoCoreSupportedCycle ρ s n hn)
    (h : Fin s.faces.length) (b u v : Fin 16)
    (hb : b.val < s.B) (hu : s.B ≤ u.val) (hv : s.B ≤ v.val) (hne : u ≠ v)
    (hrow : faceVertices (s.faces.get h) = {b.val,u.val,v.val}) :
    ∃ i : Fin n, h = cy.face i ∧
      ({u,v} : Finset (Fin 16)) =
        {twoCoreInnerSite ρ s n hn i,twoCoreInnerSite ρ s n hn (next i)} := by
  classical
  let row := s.faces.get h
  have ha : ActualFace s.centers row := (s.faces_complete row).mp (List.get_mem s.faces h)
  have hc := s.faces_canonical row (List.get_mem s.faces h)
  let g : VoronoiFace s.centers := ⟨rowSites row,actualFace_sites_mem ha⟩
  have hmem (x : Fin 16) : x ∈ g.val ↔ x.val ∈ faceVertices row :=
    rowSites_mem_iff row (by omega) (by omega) hc.2.2 x
  have hbg : b ∈ g.val := by apply (hmem b).mpr; change b.val ∈ faceVertices (s.faces.get h); rw [hrow]; simp
  have hug : u ∈ g.val := by apply (hmem u).mpr; change u.val ∈ faceVertices (s.faces.get h); rw [hrow]; simp
  have hvg : v ∈ g.val := by apply (hmem v).mpr; change v.val ∈ faceVertices (s.faces.get h); rw [hrow]; simp
  obtain ⟨i,hsites,hpair⟩ := twoCore_BII_face_is_selected ρ s n hn cy g b u v
    hb hu hv hne hbg hug hvg
  have hc' := s.faces_canonical (s.faces.get (cy.face i)) (List.get_mem s.faces (cy.face i))
  have heq : s.faces.get h = s.faces.get (cy.face i) :=
    sorted_rows_eq_of_sites hc hc' hsites
  exact ⟨i,s.faces_nodup.get_inj_iff.mp heq,hpair⟩

end
end DiskCovering.N16.Lower.Classification
