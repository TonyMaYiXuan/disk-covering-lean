module

public import DiskCovering.N16.Lower.Classification.TwoCoreShortEars

@[expose] public section

/-! Actual outer edges and their original mixed-face rows.  The explicit
non-ear hypothesis is discharged by the separate ear exclusion. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical

noncomputable section

/-- A real boundary edge not belonging to a BBB face has exactly one BBI
row.  The result keeps the index of `s.faces`, hence also `s.witness`. -/
theorem twoCore_boundary_edge_unique_BBI (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B)
    (hclear : ∀ f : VoronoiFace s.centers,
      twoCoreOwnerAfter ρ s i 0 ∈ f.val → twoCoreOwnerAfter ρ s i 1 ∈ f.val →
      ¬ ∀ x ∈ f.val, x.val < s.B) :
    ∃! h : Fin s.faces.length, ∃ x : Fin 16, s.B ≤ x.val ∧
      faceVertices (s.faces.get h) =
        {(twoCoreOwnerAfter ρ s i 0).val,(twoCoreOwnerAfter ρ s i 1).val,x.val} := by
  classical
  let a := twoCoreOwnerAfter ρ s i 0
  let b := twoCoreOwnerAfter ρ s i 1
  have hadj : (actualLinkSkeleton s.centers).Adj a b := by
    simpa [a,b,twoCoreOwnerAfter] using twoCoreBoundary_step ρ s i
  have ha : a.val < s.B := by
    change ((finRotate s.B)^[0] i).val < s.B
    exact ((finRotate s.B)^[0] i).isLt
  have hb : b.val < s.B := by
    change ((finRotate s.B)^[1] i).val < s.B
    exact ((finRotate s.B)^[1] i).isLt
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  obtain ⟨f,haf,hbf⟩ := model.actualLink_edge_has_face s.general_position.no_three
    s.general_position.no_four s.general_position.no_boundary_triple a b hadj
  have haf' : a ∈ f.val := by simpa only [f.linkTriangle_vertices] using haf
  have hbf' : b ∈ f.val := by simpa only [f.linkTriangle_vertices] using hbf
  have hx : ∃ x : Fin 16, x ∈ f.val ∧ s.B ≤ x.val := by
    by_contra hn
    apply hclear f haf' hbf'
    intro x hxf
    by_contra h
    exact hn ⟨x,hxf,by omega⟩
  obtain ⟨x,hxf,hx⟩ := hx
  have hax : a ≠ x := by
    intro he
    have he' := congrArg Fin.val he
    omega
  have hbx : b ≠ x := by
    intro he
    have he' := congrArg Fin.val he
    omega
  have hsites : f.val = {a,b,x} := f.eq_three_members hadj.ne hax hbx haf' hbf' hxf
  obtain ⟨h,hrow,hvalues⟩ := twoCore_actual_face_row_values ρ s f
  have hshape : faceVertices (s.faces.get h) = {a.val,b.val,x.val} := by
    rw [hvalues,hsites]
    simp
  refine ⟨h,⟨x,hx,hshape⟩,?_⟩
  intro j hj
  obtain ⟨y,hy,hj⟩ := hj
  let row := s.faces.get j
  have hjactual : ActualFace s.centers row :=
    (s.faces_complete row).mp (List.get_mem s.faces j)
  have hjcanon := s.faces_canonical row (List.get_mem s.faces j)
  let g : VoronoiFace s.centers := ⟨rowSites row,actualFace_sites_mem hjactual⟩
  have hmem (z : Fin 16) : z ∈ g.val ↔ z.val ∈ faceVertices row :=
    rowSites_mem_iff row (by omega) (by omega) hjcanon.2.2 z
  have hag : a ∈ g.val := by
    apply (hmem a).mpr
    change a.val ∈ faceVertices (s.faces.get j)
    rw [hj]
    simp [a]
  have hbg : b ∈ g.val := by
    apply (hmem b).mpr
    change b.val ∈ faceVertices (s.faces.get j)
    rw [hj]
    simp [b]
  have heq : f = g := twoCoreArcEdge_unique_face ρ s i 0 f g haf' hbf' hag hbg
  have hsiteEq : rowSites (s.faces.get h) = rowSites (s.faces.get j) :=
    hrow.trans (congrArg Subtype.val heq)
  have hhcanon := s.faces_canonical (s.faces.get h) (List.get_mem s.faces h)
  have hrows : s.faces.get h = s.faces.get j := sorted_rows_eq_of_sites hhcanon hjcanon hsiteEq
  exact (s.faces_nodup.get_inj_iff.mp hrows).symm

/-- The other side of an actual ear base is a unique BBI row, provided the
known ear is the only BBB face incident to that base. -/
theorem twoCore_ear_base_unique_BBI (ρ : ℝ) (s : TwoCoreInput ρ)
    (a b : Fin 16) (ha : a.val < s.B) (hb : b.val < s.B) (hne : a ≠ b)
    (hadj : (actualLinkSkeleton s.centers).Adj a b)
    (hnotBoundary : ¬ IsBoundaryEdge s.B a.val b.val)
    (ear : VoronoiFace s.centers) (haear : a ∈ ear.val) (hbear : b ∈ ear.val)
    (hear : ∀ z ∈ ear.val, z.val < s.B)
    (hclear : ∀ f : VoronoiFace s.centers, a ∈ f.val → b ∈ f.val → f ≠ ear →
      ¬ ∀ z ∈ f.val, z.val < s.B) :
    ∃! h : Fin s.faces.length, ∃ x : Fin 16, s.B ≤ x.val ∧
      faceVertices (s.faces.get h) = {a.val,b.val,x.val} := by
  classical
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  let e : ActualEdge s.centers := ⟨s(a,b),by simpa only [SimpleGraph.mem_edgeSet] using hadj⟩
  let S : Finset (VoronoiFace s.centers) := Finset.univ.filter
    (fun f => e.val ∈ f.linkTriangle.edges)
  have hnot : e.val.toFinset ∉ model.boundaryEdges := by
    intro he
    apply hnotBoundary
    apply (twoCore_boundary_edge_iff_model ρ s model a b hne).mpr
    simpa [e,Sym2.toFinset_mk_eq] using he
  have hcount : S.card = 2 := by
    simpa [S,hnot] using model.actualEdge_face_count s.general_position.no_three
      s.general_position.no_four s.general_position.no_boundary_triple e
  have hearmem : ear ∈ S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (ear.linkTriangle_edge a b).mpr ⟨hne,haear,hbear⟩
  have hother : ∃ f ∈ S, f ≠ ear := by
    by_contra hn
    have hsub : S ⊆ {ear} := by
      intro f hf
      have heq : f = ear := by
        by_contra heq
        exact hn ⟨f,hf,heq⟩
      simp [heq]
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega
  obtain ⟨f,hf,hfne⟩ := hother
  have hfedge : e.val ∈ f.linkTriangle.edges := (Finset.mem_filter.mp hf).2
  have hfends := (f.linkTriangle_edge a b).mp hfedge
  have hfa : a ∈ f.val := hfends.2.1
  have hfb : b ∈ f.val := hfends.2.2
  have hS : S = {ear,f} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro g hg
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> assumption
    · rw [hcount]
      simp [Ne.symm hfne]
  have hx : ∃ x : Fin 16, x ∈ f.val ∧ s.B ≤ x.val := by
    by_contra hn
    apply hclear f hfa hfb hfne
    intro x hxf
    by_contra h
    exact hn ⟨x,hxf,by omega⟩
  obtain ⟨x,hxf,hx⟩ := hx
  have hax : a ≠ x := by intro he; have he' := congrArg Fin.val he; omega
  have hbx : b ≠ x := by intro he; have he' := congrArg Fin.val he; omega
  have hsites : f.val = {a,b,x} := f.eq_three_members hne hax hbx hfa hfb hxf
  obtain ⟨h,hrow,hvalues⟩ := twoCore_actual_face_row_values ρ s f
  have hshape : faceVertices (s.faces.get h) = {a.val,b.val,x.val} := by
    rw [hvalues,hsites]
    simp
  refine ⟨h,⟨x,hx,hshape⟩,?_⟩
  intro j hj
  obtain ⟨y,hy,hj⟩ := hj
  let row := s.faces.get j
  have hjactual : ActualFace s.centers row :=
    (s.faces_complete row).mp (List.get_mem s.faces j)
  have hjcanon := s.faces_canonical row (List.get_mem s.faces j)
  let g : VoronoiFace s.centers := ⟨rowSites row,actualFace_sites_mem hjactual⟩
  have hmem (z : Fin 16) : z ∈ g.val ↔ z.val ∈ faceVertices row :=
    rowSites_mem_iff row (by omega) (by omega) hjcanon.2.2 z
  have hag : a ∈ g.val := by
    apply (hmem a).mpr
    change a.val ∈ faceVertices (s.faces.get j)
    rw [hj]
    simp
  have hbg : b ∈ g.val := by
    apply (hmem b).mpr
    change b.val ∈ faceVertices (s.faces.get j)
    rw [hj]
    simp
  have hyg : y ∈ g.val := by
    apply (hmem y).mpr
    change y.val ∈ faceVertices (s.faces.get j)
    rw [hj]
    simp
  have hgS : g ∈ S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (g.linkTriangle_edge a b).mpr ⟨hne,hag,hbg⟩
  have hgNotEar : g ≠ ear := by
    intro he
    have := hear y (by simpa [he] using hyg)
    omega
  rw [hS] at hgS
  have hgf : g = f := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hgS
    rcases hgS with he | he
    · exact False.elim (hgNotEar he)
    · exact he
  have hsiteEq : rowSites (s.faces.get h) = rowSites (s.faces.get j) :=
    hrow.trans (congrArg Subtype.val hgf.symm)
  have hhcanon := s.faces_canonical (s.faces.get h) (List.get_mem s.faces h)
  have hrows : s.faces.get h = s.faces.get j := sorted_rows_eq_of_sites hhcanon hjcanon hsiteEq
  exact (s.faces_nodup.get_inj_iff.mp hrows).symm

end
end DiskCovering.N16.Lower.Classification
