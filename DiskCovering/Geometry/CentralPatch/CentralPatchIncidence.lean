module

public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundaryData

@[expose] public section

/-!
Exact edge incidences in a subset of the actual Voronoi faces.  A free
directed edge is equivalent to one incident patch face.  Once a real edge
has a patch face, all other edges have two.  The proof uses the true
empty-circle orientation and the complete original face set.
-/

namespace DiskCovering.Geometry.CentralPatch.CentralPatchIncidence

open DiskCovering.Geometry.UnitDiskVoronoi Radial.RadialNormalization UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary FiniteComplex.FiniteBoundaryIntegral
open scoped Classical
noncomputable section

def pairFaces {n : ℕ} (c : Fin n→Point) (Q : Finset (Fin n)) (a b : Fin n) :
    Finset (VoronoiFace c) := (faces c Q).filter (fun f=>a∈f.val ∧ b∈f.val)

theorem mem_pairFaces {n : ℕ} {c : Fin n→Point} {Q : Finset (Fin n)}
    {a b : Fin n} {f : VoronoiFace c} :
    f∈pairFaces c Q a b ↔ f.val⊆Q ∧ a∈f.val ∧ b∈f.val := by
  simp [pairFaces,faces]

theorem positive_no_reverse {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) {a b : Fin n}
    (hab : (a,b)∈directedEdges (positiveTriangle f)) :
    (b,a)∉directedEdges (positiveTriangle f) := by
  let t:=positiveTriangle f
  have ht:=positiveTriangle_valid h f
  have hab':t.a≠t.b:=ht.1.1
  have hbc':t.b≠t.c:=ht.2.1.1
  have hca':t.c≠t.a:=ht.2.2.1
  change (a,b)∈directedEdges t at hab
  change (b,a)∉directedEdges t
  intro hba
  simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hab hba
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals rcases hba with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  all_goals aesop

theorem pair_card_le_two {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n)) {a b : Fin n} (hab : a≠b) :
    (pairFaces c Q a b).card≤2 := by
  have hsub : (pairFaces c Q a b).image Subtype.val⊆voronoiPairFaces c a b := by
    intro s hs
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hs
    have hh:=mem_pairFaces.mp hf
    exact Finset.mem_filter.mpr ⟨f.property,hh.2⟩
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
  exact hc.trans (voronoiPairFaces_card_le_two c h.distinct h.no_three_collinear
    h.no_four_cocircular h.no_boundary_circumcenter hab)

theorem pair_card_one_of_rim {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)} {a b : Fin n}
    (he : (a,b)∈rim c Q) : (pairFaces c Q a b).card=1 := by
  have hm:=Finset.mem_filter.mp he
  obtain ⟨f,hf,hef⟩:=Finset.mem_biUnion.mp hm.1
  obtain ⟨d,hd,ha,hb,hab,_,_,_⟩:=directed_edge_owners h f hef
  have hfm : f∈pairFaces c Q a b := Finset.mem_filter.mpr ⟨hf,ha,hb⟩
  have hT : pairFaces c Q a b={f} := by
    ext g
    constructor
    · intro hg
      have hh:=Finset.mem_filter.mp hg
      have hor:= (directed_or_swap_iff (UnitDiskVoronoi.VoronoiInteriorLink.siteGraph c)
        (positiveTriangle g) (positiveTriangle_valid h g) a b).mpr
        ⟨hab,by simpa only [positiveTriangle_vertices] using hh.2.1,
          by simpa only [positiveTriangle_vertices] using hh.2.2⟩
      apply Finset.mem_singleton.mpr
      rcases hor with hor | hor
      · exact directed_edge_unique h g f (a,b) hor hef
      · exact False.elim (hm.2 (Finset.mem_biUnion.mpr ⟨g,hh.1,hor⟩))
    · intro hg
      have hh:=Finset.mem_singleton.mp hg
      subst g
      exact hfm
  rw [hT,Finset.card_singleton]

theorem pairFaces_swap {n : ℕ} (c : Fin n→Point) (Q : Finset (Fin n)) (a b : Fin n) :
    pairFaces c Q a b=pairFaces c Q b a := by
  ext f
  simp only [mem_pairFaces,and_comm]

theorem rim_of_pair_card_one {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)} {a b : Fin n}
    (hab : a≠b) (hc : (pairFaces c Q a b).card=1) :
    (a,b)∈rim c Q ∨ (b,a)∈rim c Q := by
  obtain ⟨f,hf⟩:=Finset.card_eq_one.mp hc
  have hfm : f∈pairFaces c Q a b := by rw [hf]; simp
  have hfm':=Finset.mem_filter.mp hfm
  have hor:= (directed_or_swap_iff (UnitDiskVoronoi.VoronoiInteriorLink.siteGraph c)
    (positiveTriangle f) (positiveTriangle_valid h f) a b).mpr
    ⟨hab,by simpa only [positiveTriangle_vertices] using hfm'.2.1,
      by simpa only [positiveTriangle_vertices] using hfm'.2.2⟩
  have make {a b : Fin n} (he : (a,b)∈directedEdges (positiveTriangle f))
      (hf' : pairFaces c Q a b={f}) : (a,b)∈rim c Q := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨f,hfm'.1,he⟩,?_⟩
    intro hrev
    obtain ⟨g,hg,hge⟩:=Finset.mem_biUnion.mp hrev
    obtain ⟨d,hd,hb,ha,_,_,_,_⟩:=directed_edge_owners h g hge
    have hgm : g∈pairFaces c Q a b := Finset.mem_filter.mpr ⟨hg,ha,hb⟩
    rw [hf',Finset.mem_singleton] at hgm
    subst g
    exact positive_no_reverse h f he hge
  rcases hor with hor | hor
  · exact Or.inl (make hor hf)
  · exact Or.inr (make hor (by rw [pairFaces_swap c Q b a]; exact hf))

theorem pair_card_one_iff_rim {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)} {a b : Fin n} (hab : a≠b) :
    (pairFaces c Q a b).card=1 ↔ (a,b)∈rim c Q ∨ (b,a)∈rim c Q := by
  constructor
  · exact rim_of_pair_card_one h hab
  · rintro (he | he)
    · exact pair_card_one_of_rim h he
    · rw [pairFaces_swap]
      exact pair_card_one_of_rim h he

/-- Nonemptiness is supplied by actual block geometry.  The alternative
between one and two faces is then an exact finite incidence statement. -/
theorem pair_card {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)} {a b : Fin n}
    (hab : a≠b) (hne : (pairFaces c Q a b).Nonempty) :
    (pairFaces c Q a b).card=
      if (a,b)∈rim c Q ∨ (b,a)∈rim c Q then 1 else 2 := by
  by_cases hb : (a,b)∈rim c Q ∨ (b,a)∈rim c Q
  · rw [ite_eq_left hb]
    exact (pair_card_one_iff_rim h hab).mpr hb
  · rw [ite_eq_right hb]
    have hnot : (pairFaces c Q a b).card≠1 := by
      intro hh
      exact hb ((pair_card_one_iff_rim h hab).mp hh)
    have hl:=Finset.card_pos.mpr hne
    have hu:=pair_card_le_two h Q hab
    omega

theorem _root_.DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data.rim_pair_iff_cycle
    {n : ℕ} {c : Fin n→Point} {Q : Finset (Fin n)}
    (D : Data c Q) (a b : Fin n) :
    ((a,b)∈rim c Q ∨ (b,a)∈rim c Q) ↔
      ∃ i : Fin D.size,
        (a=D.vertex i ∧ b=D.vertex (finRotate D.size i)) ∨
        (b=D.vertex i ∧ a=D.vertex (finRotate D.size i)) := by
  rw [D.rim_complete]
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Prod.mk.injEq]
  constructor
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨i,Or.inl ⟨hi.1.symm,hi.2.symm⟩⟩
    · exact ⟨i,Or.inr ⟨hi.1.symm,hi.2.symm⟩⟩
  · rintro ⟨i,(hi | hi)⟩
    · exact Or.inl ⟨i,⟨hi.1.symm,hi.2.symm⟩⟩
    · exact Or.inr ⟨i,⟨hi.1.symm,hi.2.symm⟩⟩

abbrev Data.rim_pair_iff_cycle := @CentralPatchBoundary.Data.rim_pair_iff_cycle


end
end DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
