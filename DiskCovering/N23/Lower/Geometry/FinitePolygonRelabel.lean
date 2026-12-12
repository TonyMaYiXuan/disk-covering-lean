module

public import DiskCovering.N23.Lower.Geometry.FinitePolygonTriangulation
public import DiskCovering.N23.Lower.Geometry.FiniteBoundaryMap

@[expose] public section

/-! Relabel a complete oriented polygon complex.  Reversing the vertex
cycle reverses every triangle orientation at the same time.  The computed
boundary, free edges and Euler count are transported, so the resulting
polygon triangulation is obtained from the same original face type. -/

namespace DiskCovering.N23.Lower.Geometry.FinitePolygonRelabel

open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N23.Lower.Geometry.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex

variable {n : Nat}

def edgeMap (p : Fin n≃Fin n) (reverse : Bool) (e : Fin n×Fin n) : Fin n×Fin n :=
  if reverse then (p e.2,p e.1) else (p e.1,p e.2)

def mappedTri (p : Fin n≃Fin n) (reverse : Bool) (t : Triangle (Fin n)) : Triangle (Fin n) :=
  if reverse then ⟨p t.a,p t.c,p t.b⟩ else ⟨p t.a,p t.b,p t.c⟩

theorem edgeMap_injective (p : Fin n≃Fin n) (reverse : Bool) :
    Function.Injective (edgeMap p reverse) := by
  intro a b hab
  cases reverse
  · exact Prod.ext (p.injective (congrArg Prod.fst hab))
      (p.injective (congrArg Prod.snd hab))
  · exact Prod.ext (p.injective (congrArg Prod.snd hab))
      (p.injective (congrArg Prod.fst hab))

theorem edgeMap_swap (p : Fin n≃Fin n) (reverse : Bool) (e : Fin n×Fin n) :
    edgeMap p reverse e.swap=(edgeMap p reverse e).swap := by
  cases reverse <;> rfl

theorem mappedTri_vertices (p : Fin n≃Fin n) (reverse : Bool) (t : Triangle (Fin n)) :
    (mappedTri p reverse t).vertices=t.vertices.image p := by
  cases reverse <;> ext a <;> simp only [mappedTri,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.image_insert,
    Finset.image_singleton,Finset.mem_insert,Finset.mem_singleton] <;> tauto

theorem mappedTri_directed (p : Fin n≃Fin n) (reverse : Bool) (t : Triangle (Fin n)) :
    directedEdges (mappedTri p reverse t)=(directedEdges t).image (edgeMap p reverse) := by
  cases reverse <;> ext e <;> simp only [mappedTri,directedEdges,Finset.image_insert,
    Finset.image_singleton,edgeMap,Finset.mem_insert,Finset.mem_singleton] <;> tauto

theorem mem_edge_image (p : Fin n≃Fin n) (reverse : Bool)
    (A : Finset (Fin n×Fin n)) (e : Fin n×Fin n) :
    edgeMap p reverse e∈A.image (edgeMap p reverse) ↔ e∈A := by
  constructor
  · intro h
    obtain ⟨d,hd,hde⟩ := Finset.mem_image.mp h
    exact (edgeMap_injective p reverse hde) ▸ hd
  · exact Finset.mem_image_of_mem _

theorem allEdges_image {F : Type*} [DecidableEq F] (p : Fin n≃Fin n) (reverse : Bool)
    (S : Finset F) (E : F→Finset (Fin n×Fin n)) :
    allEdges S (fun f=>(E f).image (edgeMap p reverse))=
      (allEdges S E).image (edgeMap p reverse) := by
  ext e
  constructor
  · intro he
    obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hef
    exact Finset.mem_image.mpr ⟨d,Finset.mem_biUnion.mpr ⟨f,hf,hd⟩,rfl⟩
  · intro he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f,hf,hdf⟩ := Finset.mem_biUnion.mp hd
    exact Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_image.mpr ⟨d,hdf,rfl⟩⟩

theorem boundary_image {F : Type*} [DecidableEq F] (p : Fin n≃Fin n) (reverse : Bool)
    (S : Finset F) (E : F→Finset (Fin n×Fin n)) :
    boundaryEdges S (fun f=>(E f).image (edgeMap p reverse))=
      (boundaryEdges S E).image (edgeMap p reverse) := by
  unfold boundaryEdges
  rw [allEdges_image]
  ext e
  constructor
  · intro he
    obtain ⟨he,hrev⟩ := Finset.mem_filter.mp he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    refine Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,?_⟩,rfl⟩
    intro hdrev
    exact hrev (Finset.mem_image.mpr ⟨d.swap,hdrev,edgeMap_swap p reverse d⟩)
  · intro he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    have hh := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨d,hh.1,rfl⟩,?_⟩
    intro hrev
    obtain ⟨a,ha,had⟩ := Finset.mem_image.mp hrev
    have heq : a=d.swap := edgeMap_injective p reverse
      (had.trans (edgeMap_swap p reverse d).symm)
    exact hh.2 (heq ▸ ha)

theorem vertex_image_injective (p : Fin n≃Fin n) :
    Function.Injective (fun A : Finset (Fin n)=>A.image p) := by
  intro A B he
  have hh := congrArg (fun A : Finset (Fin n)=>A.image p.symm) he
  have hid : (fun x : Fin n => p.symm (p x)) = id := funext p.symm_apply_apply
  simpa only [Finset.image_image,Function.comp_def,hid,Finset.image_id] using hh

theorem ring_image (p : Fin n≃Fin n) (reverse : Bool)
    (hnext : ∀i : Fin n,if reverse then p i=finRotate n (p (finRotate n i))
      else p (finRotate n i)=finRotate n (p i)) :
    (ring n).image (edgeMap p reverse)=ring n := by
  ext e
  constructor
  · intro he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    have hd' := (mem_ring d.1 d.2).mp hd
    cases hr : reverse
    · change (p d.1,p d.2)∈ring n
      apply (mem_ring _ _).mpr
      rw [hd']
      have h := hnext d.1
      rw [hr,ite_eq_right Bool.false_ne_true] at h
      exact h
    · change (p d.2,p d.1)∈ring n
      apply (mem_ring _ _).mpr
      rw [hd']
      have h := hnext d.1
      rw [hr,ite_eq_left rfl] at h
      exact h
  · intro he
    have he' := (mem_ring e.1 e.2).mp he
    cases hr : reverse
    · let i := p.symm e.1
      refine Finset.mem_image.mpr ⟨(i,finRotate n i),(mem_ring _ _).mpr rfl,?_⟩
      apply Prod.ext
      · exact p.apply_symm_apply e.1
      · change p (finRotate n i)=e.2
        have hh : p (finRotate n i)=finRotate n (p i) := by
          have h := hnext i
          rw [hr,ite_eq_right Bool.false_ne_true] at h
          exact h
        rw [hh,show p i=e.1 from p.apply_symm_apply e.1,he']
    · let i := (finRotate n).symm (p.symm e.1)
      have hi : p (finRotate n i)=e.1 := by
        dsimp [i]
        rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      refine Finset.mem_image.mpr ⟨(i,finRotate n i),(mem_ring _ _).mpr rfl,?_⟩
      apply Prod.ext
      · exact hi
      · change p i=e.2
        have hh : p i=finRotate n (p (finRotate n i)) := by
          have h := hnext i
          rw [hr,ite_eq_left rfl] at h
          exact h
        rw [hh,hi,he']

open scoped Classical
noncomputable section

variable {F : Type*} [Fintype F] [DecidableEq F]

def reindex (C : DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex.Data n F) (p : Fin n≃Fin n) (reverse : Bool)
    (hring : (ring n).image (edgeMap p reverse)=ring n) : DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex.Data n F where
  size_ge_three := C.size_ge_three
  tri f := mappedTri p reverse (C.tri f)
  distinct := by
    intro f
    have hh := C.distinct f
    cases reverse
    · exact ⟨p.injective.ne hh.1,p.injective.ne hh.2.1,p.injective.ne hh.2.2⟩
    · exact ⟨p.injective.ne hh.2.2.symm,p.injective.ne hh.2.1.symm,p.injective.ne hh.1.symm⟩
  face_injective := by
    intro f g hfg
    dsimp only at hfg
    rw [mappedTri_vertices,mappedTri_vertices] at hfg
    exact C.face_injective (vertex_image_injective p hfg)
  directed_unique := by
    intro f g e hf hg
    rw [mappedTri_directed] at hf hg
    obtain ⟨a,ha,hae⟩ := Finset.mem_image.mp hf
    obtain ⟨b,hb,hbe⟩ := Finset.mem_image.mp hg
    have hab := edgeMap_injective p reverse (hae.trans hbe.symm)
    exact C.directed_unique f g a ha (hab.symm ▸ hb)
  free := by
    intro S hS
    obtain ⟨e,he,hcount⟩ := C.free S hS
    refine ⟨edgeMap p reverse e,?_,?_⟩
    · obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he
      refine Finset.mem_biUnion.mpr ⟨f,hf,?_⟩
      rw [mappedTri_directed]
      exact Finset.mem_image_of_mem _ hef
    · have hs :
          S.filter (fun f=>edgeMap p reverse e∈directedEdges (mappedTri p reverse (C.tri f)) ∨
            (edgeMap p reverse e).swap∈directedEdges (mappedTri p reverse (C.tri f)))=
          S.filter (fun f=>e∈directedEdges (C.tri f) ∨ e.swap∈directedEdges (C.tri f)) := by
        ext f
        simp only [Finset.mem_filter,mappedTri_directed,←edgeMap_swap,mem_edge_image]
      rw [hs]
      exact hcount
  boundary := by
    simp_rw [mappedTri_directed]
    rw [boundary_image,C.boundary,hring]
  face_count := C.face_count

theorem reindex_vertices (C : DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex.Data n F) (p : Fin n≃Fin n)
    (reverse : Bool) (hring : (ring n).image (edgeMap p reverse)=ring n) (f : F) :
    ((reindex C p reverse hring).tri f).vertices=(C.tri f).vertices.image p :=
  mappedTri_vertices p reverse (C.tri f)

theorem reindex_triangulates (C : DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex.Data n F) (p : Fin n≃Fin n)
    (reverse : Bool) (hring : (ring n).image (edgeMap p reverse)=ring n) :
    DiskCovering.N23.Lower.Combinatorics.PolygonTriangulation.Triangulates 0 (n-1) (DiskCovering.N23.Lower.Geometry.FinitePolygonComplex.Data.sortedFaces (reindex C p reverse hring)) :=
  (DiskCovering.N23.Lower.Geometry.FinitePolygonComplex.Data.triangulates (reindex C p reverse hring))


end
end DiskCovering.N23.Lower.Geometry.FinitePolygonRelabel
