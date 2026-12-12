module

public import DiskCovering.N12.Lower.Classification.BoundaryDual
public import DiskCovering.N12.Lower.Geometry.FiniteComplexEmbedding

@[expose] public section

/-! Literal face incidences of the two components. Collapsing the duplicated
root vertex is injective on either component separately, and every component
face is exactly one surviving original face. -/

namespace DiskCovering.N12.Lower.Classification.BoundaryRoot
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.N12.Lower.Energy.Metric
noncomputable section
attribute [local instance] Classical.propDecidable
variable {B I : ℕ} {fs : List Face} {D : LegalDisk B I fs} (r : BoundaryRoot D)

def sideBoundaryCount : Bool → ℕ
  | false => r.vertex.val+1
  | true => B-r.vertex.val

def outerVertex (_r : BoundaryRoot D) : Bool → Fin (B+I)
  | false => D.rootLeft
  | true => D.rootRight

def vertexCopy : Bool → Fin (B+I) ⊕ Unit
  | false => Sum.inl r.vertex
  | true => Sum.inr ()

theorem outer_ne_vertex (side : Bool) : r.outerVertex side ≠ r.vertex := by
  cases side
  · exact r.vertex_ne_left.symm
  · exact r.vertex_ne_right.symm

theorem outer_side (side : Bool) : r.componentSide (Sum.inl (r.outerVertex side))=side := by
  cases side
  · exact r.componentSide_left
  · exact r.componentSide_right

theorem copy_side (side : Bool) : r.componentSide (r.vertexCopy side)=side := by
  cases side
  · exact r.componentSide_copy_left
  · exact r.componentSide_copy_right

def sideCollapse (side : Bool) : r.SideVertex side ↪ Fin (B+I) where
  toFun x := collapseVertex r.vertex x.val
  inj' := by
    intro x y hxy
    rcases x with ⟨x,hx⟩
    rcases y with ⟨y,hy⟩
    apply Subtype.ext
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl hxy
      | inr u =>
        cases u
        change x=r.vertex at hxy
        subst x
        have hl := r.componentSide_copy_left
        have hr := r.componentSide_copy_right
        simp_all
    | inr u =>
      cases u
      cases y with
      | inl y =>
        change r.vertex=y at hxy
        subst y
        have hl := r.componentSide_copy_left
        have hr := r.componentSide_copy_right
        simp_all
      | inr v => cases v; rfl

def sideFaces (side : Bool) : r.SideFace side → Finset (r.SideVertex side) :=
  fun f => (r.sideTriangle side f).vertices

theorem split_vertices_collapse (t : Triangle (Fin (B+I))) :
    (t.split r.vertex r.splitSide).vertices.image (collapseVertex r.vertex) = t.vertices := by
  simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.split,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,collapse_splitEnd]

theorem sideFaces_collapse_image (side : Bool) (f : r.SideFace side) :
    (r.sideFaces side f).image (r.sideCollapse side) = (D.triangle f.val).vertices := by
  calc
    _ = ((r.sideTriangle side f).vertices.image Subtype.val).image
        (collapseVertex r.vertex) := by rw [Finset.image_image]; rfl
    _ = ((D.triangle f.val).split r.vertex r.splitSide).vertices.image
        (collapseVertex r.vertex) := by rw [r.sideTriangle_vertices_image]
    _ = _ := r.split_vertices_collapse _

theorem sideFaces_contains (side : Bool) (f : r.SideFace side) (x : r.SideVertex side) :
    x ∈ r.sideFaces side f ↔ containsVertex fs f.val (r.sideCollapse side x).val := by
  rw [← D.triangle_mem,← r.sideFaces_collapse_image side f]
  constructor
  · exact Finset.mem_image_of_mem _
  · intro hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
    exact (r.sideCollapse side).injective he ▸ hy

theorem sideFaces_card (side : Bool) (f : r.SideFace side) :
    (r.sideFaces side f).card=3 :=
  (r.sideTriangle side f).card_vertices (r.sideGraph side) (r.sideTriangle_valid side f)

theorem sideFaces_injective (side : Bool) : Function.Injective (r.sideFaces side) := by
  intro f g he
  apply Subtype.ext
  apply D.triangle_unique
  rw [← r.sideFaces_collapse_image side f,← r.sideFaces_collapse_image side g,he]

/-- The non-cut member of any original pair fixes the component of every
remaining face containing that pair. -/
theorem remaining_pair_side (side : Bool) (x y : r.SideVertex side) (hxy : x ≠ y)
    (f : Fin fs.length) (hf : f ≠ r.face)
    (hfx : containsVertex fs f (r.sideCollapse side x).val)
    (hfy : containsVertex fs f (r.sideCollapse side y).val) : r.faceSide f=side := by
  have hc : r.sideCollapse side x ≠ r.sideCollapse side y :=
    (r.sideCollapse side).injective.ne hxy
  have hmem (z : r.SideVertex side) (hz : r.sideCollapse side z ≠ r.vertex)
      (hfz : containsVertex fs f (r.sideCollapse side z).val) : r.faceSide f=side := by
    have hz' : z.val=Sum.inl (r.sideCollapse side z) := by
      rcases z with ⟨z,hzside⟩
      cases z with
      | inl z => rfl
      | inr u => cases u; exact False.elim (hz rfl)
    have hm := (D.triangle f).split_preserves_inl r.vertex r.splitSide hz
      ((D.triangle_mem f _).2 hfz)
    rw [← hz'] at hm
    exact (r.split_face_side f hf z.val hm).symm.trans z.property
  by_cases hx : r.sideCollapse side x=r.vertex
  · apply hmem y (by intro hy; exact hc (hx.trans hy.symm)) hfy
  · exact hmem x hx hfx

def originalPairFaces (side : Bool) (x y : r.SideVertex side) : Finset (Fin fs.length) :=
  Finset.univ.filter (fun f => containsVertex fs f (r.sideCollapse side x).val ∧
    containsVertex fs f (r.sideCollapse side y).val)

theorem side_pairCount_eq_erase (side : Bool) (x y : r.SideVertex side) (hxy : x ≠ y) :
    DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.pairCount (r.sideFaces side) x y =
      ((r.originalPairFaces side x y).erase r.face).card := by
  let p : Finset (r.SideFace side) := Finset.univ.filter
    (fun f => x ∈ r.sideFaces side f ∧ y ∈ r.sideFaces side f)
  have himage : p.image Subtype.val=(r.originalPairFaces side x y).erase r.face := by
    ext f
    constructor
    · intro hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      have hgp := (r.mem_facePartition side g.val).1 g.property
      have hgm := (Finset.mem_filter.mp hg).2
      exact Finset.mem_erase.mpr ⟨hgp.1,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(r.sideFaces_contains side g x).1 hgm.1,
          (r.sideFaces_contains side g y).1 hgm.2⟩⟩
    · intro hf
      have hfr := (Finset.mem_erase.mp hf).1
      have hfp := (Finset.mem_filter.mp (Finset.mem_erase.mp hf).2).2
      have hs := r.remaining_pair_side side x y hxy f hfr hfp.1 hfp.2
      let g : r.SideFace side := ⟨f,(r.mem_facePartition side f).2 ⟨hfr,hs⟩⟩
      refine Finset.mem_image.mpr ⟨g,?_,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (r.sideFaces_contains side g x).2 hfp.1,(r.sideFaces_contains side g y).2 hfp.2⟩
  have hc := Finset.card_image_of_injective p Subtype.val_injective
  rw [himage] at hc
  exact hc.symm

theorem side_pairCount_formula (side : Bool) (x y : r.SideVertex side) (hxy : x ≠ y) :
    DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.pairCount (r.sideFaces side) x y =
      pairFaceCount fs (r.sideCollapse side x).val (r.sideCollapse side y).val -
        if containsVertex fs r.face (r.sideCollapse side x).val ∧
          containsVertex fs r.face (r.sideCollapse side y).val then 1 else 0 := by
  rw [r.side_pairCount_eq_erase side x y hxy]
  by_cases hr : containsVertex fs r.face (r.sideCollapse side x).val ∧
      containsVertex fs r.face (r.sideCollapse side y).val
  · have hm : r.face ∈ r.originalPairFaces side x y := by simp [originalPairFaces,hr]
    rw [Finset.card_erase_of_mem hm,ite_eq_left hr]
    rfl
  · have hm : r.face ∉ r.originalPairFaces side x y := by simp [originalPairFaces,hr]
    rw [Finset.erase_eq_of_notMem hm,ite_eq_right hr,Nat.sub_zero]
    rfl

theorem root_spoke_boundary_iff (side : Bool) :
    boundaryPair B r.vertex.val (r.outerVertex side).val ↔ r.sideBoundaryCount side=2 := by
  have hv := r.boundary
  have hB := D.boundary_ge_three
  have hmod : (r.vertex.val+1)%B=r.vertex.val+1 := Nat.mod_eq_of_lt (by omega)
  have hmod₁ : (0+1)%B=1 := Nat.mod_eq_of_lt (by omega)
  have hmodlast : (B-1+1)%B=0 := by rw [show B-1+1=B by omega,Nat.mod_self]
  cases side <;> simp only [outerVertex,sideBoundaryCount,DiskCovering.N12.Lower.Classification.LegalDisk.rootLeft,
    DiskCovering.N12.Lower.Classification.LegalDisk.rootRight,boundaryPair,hmod,hmod₁,hmodlast] <;> omega

theorem remaining_spoke_exists (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side) :
    ∃ f : Fin fs.length, f ≠ r.face ∧ containsVertex fs f r.vertex.val ∧
      containsVertex fs f (r.outerVertex side).val := by
  have hne : r.vertex ≠ r.outerVertex side := (r.outer_ne_vertex side).symm
  have hadj : siteAdj (B+I) fs r.vertex (r.outerVertex side) := by
    cases side
    · exact r.leftAtVertex.property
    · exact r.rightAtVertex.property
  have hn : ¬ boundaryPair B r.vertex.val (r.outerVertex side).val := by
    rw [r.root_spoke_boundary_iff]
    omega
  have hc := D.pair_incidence r.vertex (r.outerVertex side) hne
  rw [ite_eq_right hn,ite_eq_left hadj] at hc
  let p : Finset (Fin fs.length) := Finset.univ.filter (fun f =>
    containsVertex fs f r.vertex.val ∧ containsVertex fs f (r.outerVertex side).val)
  have hr : r.face ∈ p := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,r.root_contains_vertex,?_⟩
    cases side
    · exact r.root_contains_left
    · exact r.root_contains_right
  have hp : 0<(p.erase r.face).card := by
    rw [Finset.card_erase_of_mem hr]
    change 0<pairFaceCount fs r.vertex.val (r.outerVertex side).val-1
    omega
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hp
  exact ⟨f,(Finset.mem_erase.mp hf).1,(Finset.mem_filter.mp (Finset.mem_erase.mp hf).2).2⟩

theorem split_spoke_copy_mem (side : Bool) (f : Fin fs.length) (hf : f ≠ r.face)
    (hv : containsVertex fs f r.vertex.val)
    (ho : containsVertex fs f (r.outerVertex side).val) :
    r.vertexCopy side ∈ ((D.triangle f).split r.vertex r.splitSide).vertices := by
  have hm := (D.triangle f).split_contains_copy r.erasedSkeleton r.vertex r.splitSide
    (r.remaining_triangle_valid f hf) (r.split_compatible f hf) (r.outer_ne_vertex side)
    ((D.triangle_mem f r.vertex).2 hv) ((D.triangle_mem f _).2 ho)
  cases side
  · simpa [outerVertex,vertexCopy,r.splitSide_left] using hm
  · simpa [outerVertex,vertexCopy,r.splitSide_right] using hm

/-- Every vertex of a proper (at least three boundary vertices) component
belongs to an actual surviving face. -/
theorem side_all_vertices (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side) :
    ∀ x, DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.Occurs (r.sideFaces side) x := by
  intro x
  have lift (f : Fin fs.length) (hf : f ≠ r.face)
      (hx : x.val ∈ ((D.triangle f).split r.vertex r.splitSide).vertices) :
      DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.Occurs (r.sideFaces side) x := by
    have hs := (r.split_face_side f hf x.val hx).symm.trans x.property
    let g : r.SideFace side := ⟨f,(r.mem_facePartition side f).2 ⟨hf,hs⟩⟩
    refine ⟨g,?_⟩
    rw [← r.sideTriangle_vertices_image side g] at hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
    exact (Subtype.ext he : y=x) ▸ hy
  obtain ⟨f,hf,hfv,hfo⟩ := r.remaining_spoke_exists side hproper
  by_cases hcopy : x.val=r.vertexCopy side
  · apply lift f hf
    rw [hcopy]
    exact r.split_spoke_copy_mem side f hf hfv hfo
  by_cases houter : x.val=Sum.inl (r.outerVertex side)
  · apply lift f hf
    rw [houter]
    exact (D.triangle f).split_preserves_inl r.vertex r.splitSide (r.outer_ne_vertex side)
      ((D.triangle_mem f _).2 hfo)
  have hxinl : ∃ a : Fin (B+I), a ≠ r.vertex ∧ a ≠ D.rootLeft ∧ a ≠ D.rootRight ∧
      x.val=Sum.inl a := by
    rcases x with ⟨x,hxs⟩
    cases x with
    | inr u =>
      cases u
      have hs := r.componentSide_copy_right
      have hside : side=true := by rw [hs] at hxs; exact hxs.symm
      exact False.elim (hcopy (by
        change Sum.inr () = r.vertexCopy side
        rw [hside]; rfl))
    | inl a =>
      have hav : a ≠ r.vertex := by
        intro ha
        subst a
        have hs := r.componentSide_copy_left
        have hside : side=false := by rw [hs] at hxs; exact hxs.symm
        exact hcopy (by
          change Sum.inl r.vertex = r.vertexCopy side
          rw [hside]; rfl)
      have hal : a ≠ D.rootLeft := by
        intro ha
        subst a
        have hs := r.componentSide_left
        have hside : side=false := by rw [hs] at hxs; exact hxs.symm
        exact houter (by
          change Sum.inl D.rootLeft = Sum.inl (r.outerVertex side)
          rw [hside]; rfl)
      have har : a ≠ D.rootRight := by
        intro ha
        subst a
        have hs := r.componentSide_right
        have hside : side=true := by rw [hs] at hxs; exact hxs.symm
        exact houter (by
          change Sum.inl D.rootRight = Sum.inl (r.outerVertex side)
          rw [hside]; rfl)
      exact ⟨a,hav,hal,har,rfl⟩
  obtain ⟨a,hav,hal,har,hxa⟩ := hxinl
  obtain ⟨g,hg⟩ := D.all_vertices a
  have hgr : g ≠ r.face := by
    intro he
    subst g
    simp only [containsVertex,r.face_eq,faceVertices,Finset.mem_insert,
      Finset.mem_singleton] at hg
    rcases hg with h | h | h
    · exact hal (Fin.ext h)
    · exact hav (Fin.ext h)
    · exact har (Fin.ext h)
  apply lift g hgr
  rw [hxa]
  exact (D.triangle g).split_preserves_inl r.vertex r.splitSide hav ((D.triangle_mem g a).2 hg)

/-- On a fixed component, an original vertex different from the cut vertex
has only its original copy. -/
theorem sideCollapse_eq_noncut (side : Bool) (x : r.SideVertex side)
    (a : Fin (B+I)) (ha : a ≠ r.vertex) (hx : r.sideCollapse side x=a) :
    x.val=Sum.inl a := by
  rcases x with ⟨x,hxs⟩
  cases x with
  | inl x => exact congrArg Sum.inl hx
  | inr u => cases u; exact False.elim (ha hx.symm)

theorem side_of_collapse_left (side : Bool) (x : r.SideVertex side)
    (hx : r.sideCollapse side x=D.rootLeft) : side=false := by
  have he := r.sideCollapse_eq_noncut side x D.rootLeft r.vertex_ne_left.symm hx
  have hs := x.property
  rw [he,r.componentSide_left] at hs
  exact hs.symm

theorem side_of_collapse_right (side : Bool) (x : r.SideVertex side)
    (hx : r.sideCollapse side x=D.rootRight) : side=true := by
  have he := r.sideCollapse_eq_noncut side x D.rootRight r.vertex_ne_right.symm hx
  have hs := x.property
  rw [he,r.componentSide_right] at hs
  exact hs.symm

private theorem boundaryPair_comm (a b : ℕ) : boundaryPair B a b ↔ boundaryPair B b a := by
  simp only [boundaryPair]
  tauto

/-- In a proper component a removed root-face edge was originally an
internal edge, so exactly one incident face remains. -/
theorem root_pair_not_boundary (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side)
    (x y : r.SideVertex side) (hxy : x ≠ y)
    (hr : containsVertex fs r.face (r.sideCollapse side x).val ∧
      containsVertex fs r.face (r.sideCollapse side y).val) :
    ¬ boundaryPair B (r.sideCollapse side x).val (r.sideCollapse side y).val := by
  have hcxy := (r.sideCollapse side).injective.ne hxy
  have he := (D.triangle_edge_iff r.face _ _ hcxy).2 hr
  rw [r.root_triangle_edges] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  intro hb
  rcases he with he | he | he
  · rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · have hs := r.side_of_collapse_left side x hx
      subst side
      have hsp : boundaryPair B r.vertex.val (r.outerVertex false).val := by
        rw [hx,hy] at hb
        exact (boundaryPair_comm _ _).1 hb
      have hk := (r.root_spoke_boundary_iff false).1 hsp
      omega
    · have hs := r.side_of_collapse_left side y hy
      subst side
      have hsp : boundaryPair B r.vertex.val (r.outerVertex false).val := by
        simpa only [hx,hy,outerVertex] using hb
      have hk := (r.root_spoke_boundary_iff false).1 hsp
      omega
  · rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · have hs := r.side_of_collapse_right side y hy
      subst side
      have hsp : boundaryPair B r.vertex.val (r.outerVertex true).val := by
        simpa only [hx,hy,outerVertex] using hb
      have hk := (r.root_spoke_boundary_iff true).1 hsp
      omega
    · have hs := r.side_of_collapse_right side x hx
      subst side
      have hsp : boundaryPair B r.vertex.val (r.outerVertex true).val := by
        rw [hx,hy] at hb
        exact (boundaryPair_comm _ _).1 hb
      have hk := (r.root_spoke_boundary_iff true).1 hsp
      omega
  · rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · have hs₁ := r.side_of_collapse_right side x hx
      have hs₂ := r.side_of_collapse_left side y hy
      simp_all
    · have hs₁ := r.side_of_collapse_left side x hx
      have hs₂ := r.side_of_collapse_right side y hy
      simp_all

/-- The new boundary consists of surviving old boundary edges together
with the two exposed root-face sides. -/
def sideBoundaryPair (side : Bool) (x y : r.SideVertex side) : Prop :=
  boundaryPair B (r.sideCollapse side x).val (r.sideCollapse side y).val ∨
    (containsVertex fs r.face (r.sideCollapse side x).val ∧
      containsVertex fs r.face (r.sideCollapse side y).val)

theorem side_boundary_count_one (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side)
    (x y : r.SideVertex side) (hxy : x ≠ y) (hb : r.sideBoundaryPair side x y) :
    DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.pairCount (r.sideFaces side) x y=1 := by
  have hcxy := (r.sideCollapse side).injective.ne hxy
  rw [r.side_pairCount_formula side x y hxy]
  by_cases hr : containsVertex fs r.face (r.sideCollapse side x).val ∧
      containsVertex fs r.face (r.sideCollapse side y).val
  · have hnb := r.root_pair_not_boundary side hproper x y hxy hr
    have ha : siteAdj (B+I) fs (r.sideCollapse side x) (r.sideCollapse side y) :=
      ⟨hcxy,r.face,hr⟩
    rw [D.pair_incidence _ _ hcxy,ite_eq_right hnb,ite_eq_left ha,ite_eq_left hr]
  · have hold : boundaryPair B (r.sideCollapse side x).val (r.sideCollapse side y).val :=
      hb.resolve_right hr
    rw [D.pair_incidence _ _ hcxy,ite_eq_left hold,ite_eq_right hr]

theorem side_pair_incidence (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side)
    (x y : r.SideVertex side) (hxy : x ≠ y) :
    DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.pairCount (r.sideFaces side) x y =
      if r.sideBoundaryPair side x y then 1
      else if DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.SiteAdj (r.sideFaces side) x y then 2 else 0 := by
  by_cases hb : r.sideBoundaryPair side x y
  · rw [ite_eq_left hb]
    exact r.side_boundary_count_one side hproper x y hxy hb
  · rw [ite_eq_right hb]
    have ho : ¬ boundaryPair B (r.sideCollapse side x).val (r.sideCollapse side y).val :=
      fun h => hb (Or.inl h)
    have hr : ¬ (containsVertex fs r.face (r.sideCollapse side x).val ∧
        containsVertex fs r.face (r.sideCollapse side y).val) := fun h => hb (Or.inr h)
    by_cases ha : DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.SiteAdj (r.sideFaces side) x y
    · rw [ite_eq_left ha,r.side_pairCount_formula side x y hxy]
      obtain ⟨hne,f,hfx,hfy⟩ := ha
      have hold : siteAdj (B+I) fs (r.sideCollapse side x) (r.sideCollapse side y) :=
        ⟨(r.sideCollapse side).injective.ne hxy,f.val,
          (r.sideFaces_contains side f x).1 hfx,(r.sideFaces_contains side f y).1 hfy⟩
      rw [D.pair_incidence _ _ hold.1,ite_eq_right ho,ite_eq_left hold,ite_eq_right hr,Nat.sub_zero]
    · rw [ite_eq_right ha]
      exact DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.pairCount_eq_zero_of_not_adj _ hxy ha

theorem side_adj_collapse (side : Bool) (x y : r.SideVertex side)
    (hxy : (r.sideGraph side).Adj x y) :
    siteAdj (B+I) fs (r.sideCollapse side x) (r.sideCollapse side y) := by
  have he : s(x.val,y.val) ∈ r.splitSkeleton.edgeSet := hxy
  rw [splitSkeleton,splitGraph_edgeSet] at he
  obtain ⟨d,hd,he⟩ := he
  have hc := congrArg (Sym2.map (collapseVertex r.vertex)) he
  rw [collapse_splitEdge] at hc
  change d=s(r.sideCollapse side x,r.sideCollapse side y) at hc
  rw [hc] at hd
  exact (SimpleGraph.deleteEdges_adj.mp hd).1

/-- Proper components have no residual bare edges: every actual skeleton
edge is witnessed by a surviving original face. -/
theorem sideGraph_eq_faces (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side) :
    r.sideGraph side=DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph (r.sideFaces side) := by
  ext x y
  constructor
  · intro hxy
    have hold := r.side_adj_collapse side x y hxy
    have hp : 0<DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.pairCount (r.sideFaces side) x y := by
      by_cases hb : r.sideBoundaryPair side x y
      · rw [r.side_boundary_count_one side hproper x y hxy.ne hb]
        decide
      · have hr : ¬ (containsVertex fs r.face (r.sideCollapse side x).val ∧
            containsVertex fs r.face (r.sideCollapse side y).val) := fun h => hb (Or.inr h)
        have ho : ¬ boundaryPair B (r.sideCollapse side x).val (r.sideCollapse side y).val :=
          fun h => hb (Or.inl h)
        rw [r.side_pairCount_formula side x y hxy.ne,D.pair_incidence _ _ hold.1,
          ite_eq_right ho,ite_eq_left hold,ite_eq_right hr]
        decide
    obtain ⟨f,hf⟩ := Finset.card_pos.mp hp
    exact ⟨hxy.ne,f,(Finset.mem_filter.mp hf).2⟩
  · rintro ⟨hne,f,hf,hg⟩
    exact (r.sideTriangle side f).adj_of_mem_vertices (r.sideGraph side)
      (r.sideTriangle_valid side f) hne hf hg

end
end DiskCovering.N12.Lower.Classification.BoundaryRoot
