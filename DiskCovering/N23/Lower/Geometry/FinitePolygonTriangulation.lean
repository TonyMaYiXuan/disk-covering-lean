module

public import DiskCovering.N23.Lower.Geometry.FinitePolygonNoncrossing
public import DiskCovering.N23.Lower.Combinatorics.PolygonTriangulation

@[expose] public section

/-! The complete original face family of a finite polygon complex, sorted
by its actual boundary occurrences, satisfies the polygon-triangulation
specification.  Noncrossing and both incidence conditions are proved from
the complex; no triangulation or recursive peeling order is supplied. -/

namespace DiskCovering.FinitePolygonComplex.Data

open FiniteLinkEuler VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F] (C : Data n F)

def faceLabels (f : F) : Fin 3 ↪o Fin n := (C.tri f).vertices.orderEmbOfFin (C.vertices_card f)

theorem faceLabels_mem (f : F) (i : Fin 3) : C.faceLabels f i∈(C.tri f).vertices :=
  (C.tri f).vertices.orderEmbOfFin_mem (C.vertices_card f) i

theorem mem_iff_faceLabels (f : F) (a : Fin n) :
    a∈(C.tri f).vertices ↔
      a=C.faceLabels f 0 ∨ a=C.faceLabels f 1 ∨ a=C.faceLabels f 2 := by
  constructor
  · intro ha
    have hm : a∈Finset.univ.image (C.faceLabels f) := by
      unfold faceLabels
      rw [Finset.image_orderEmbOfFin_univ]
      exact ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl) <;> exact C.faceLabels_mem f _

def sortedFace (f : F) : PolygonTriangulation.Triangle :=
  ⟨(C.faceLabels f 0).val,(C.faceLabels f 1).val,(C.faceLabels f 2).val⟩

def sortedFaces : Finset PolygonTriangulation.Triangle := Finset.univ.image C.sortedFace

theorem sortedFace_map {α : Type*} [DecidableEq α] (q : Nat→α) (f : F) :
    ({q (C.sortedFace f).first,q (C.sortedFace f).middle,q (C.sortedFace f).last} : Finset α)=
      (C.tri f).vertices.image (fun i => q i.val) := by
  ext z
  simp only [sortedFace,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨C.faceLabels f 0,C.faceLabels_mem f 0,rfl⟩
    · exact ⟨C.faceLabels f 1,C.faceLabels_mem f 1,rfl⟩
    · exact ⟨C.faceLabels f 2,C.faceLabels_mem f 2,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    rcases (C.mem_iff_faceLabels f i).mp hi with rfl | rfl | rfl <;> simp

theorem sortedFace_ordered (f : F) : (C.sortedFace f).Ordered 0 (n-1) := by
  have h01 := (C.faceLabels f).strictMono (by decide : (0 : Fin 3)<1)
  have h12 := (C.faceLabels f).strictMono (by decide : (1 : Fin 3)<2)
  have hlast := (C.faceLabels f 2).isLt
  change 0≤(C.faceLabels f 0).val ∧ (C.faceLabels f 0).val<(C.faceLabels f 1).val ∧
    (C.faceLabels f 1).val<(C.faceLabels f 2).val ∧ (C.faceLabels f 2).val≤n-1
  exact ⟨Nat.zero_le _,h01,h12,by omega⟩

theorem sortedFace_injective : Function.Injective C.sortedFace := by
  intro f g he
  apply C.face_injective
  have h₀ := congrArg PolygonTriangulation.Triangle.first he
  have h₁ := congrArg PolygonTriangulation.Triangle.middle he
  have h₂ := congrArg PolygonTriangulation.Triangle.last he
  have h₀' : C.faceLabels f 0=C.faceLabels g 0 := Fin.ext h₀
  have h₁' : C.faceLabels f 1=C.faceLabels g 1 := Fin.ext h₁
  have h₂' : C.faceLabels f 2=C.faceLabels g 2 := Fin.ext h₂
  ext a
  rw [C.mem_iff_faceLabels,C.mem_iff_faceLabels,h₀',h₁',h₂']

theorem incident_sortedFace (f : F) (a b : Fin n) (hab : a.val<b.val) :
    PolygonTriangulation.incident (C.sortedFace f) a.val b.val ↔
      a∈(C.tri f).vertices ∧ b∈(C.tri f).vertices := by
  have h01 : (C.faceLabels f 0).val<(C.faceLabels f 1).val :=
    (C.faceLabels f).strictMono (by decide : (0 : Fin 3)<1)
  have h12 : (C.faceLabels f 1).val<(C.faceLabels f 2).val :=
    (C.faceLabels f).strictMono (by decide : (1 : Fin 3)<2)
  rw [PolygonTriangulation.incident_iff,C.mem_iff_faceLabels,C.mem_iff_faceLabels]
  simp only [sortedFace,← Fin.val_inj]
  omega

theorem incident_sortedFaces_count (a b : Fin n) (hab : a.val<b.val) :
    PolygonTriangulation.edgeCount C.sortedFaces a.val b.val =
      ((Finset.univ : Finset F).filter (fun f => ({a,b} : Finset (Fin n))⊆(C.tri f).vertices)).card := by
  have hs : ((Finset.univ : Finset F).filter
      (fun f => ({a,b} : Finset (Fin n))⊆(C.tri f).vertices)).image C.sortedFace =
      C.sortedFaces.filter (fun t => PolygonTriangulation.incident t a.val b.val) := by
    ext t
    simp only [sortedFaces,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact ⟨⟨f,rfl⟩,(C.incident_sortedFace f a b hab).mpr
        (by simpa [Finset.insert_subset_iff,Finset.singleton_subset_iff] using hf)⟩
    · rintro ⟨⟨f,rfl⟩,hf⟩
      exact ⟨f,by simpa [Finset.insert_subset_iff,Finset.singleton_subset_iff] using
        (C.incident_sortedFace f a b hab).mp hf,rfl⟩
  unfold PolygonTriangulation.edgeCount
  rw [← hs,Finset.card_image_of_injective _ C.sortedFace_injective]

theorem rim_iff_boundary (a b : Fin n) (hab : a.val<b.val) :
    ({a,b} : Finset (Fin n))∈C.rim ↔
      PolygonTriangulation.BoundaryEdge 0 (n-1) a.val b.val := by
  have hne : a≠b := fun he => by have := congrArg Fin.val he; omega
  rw [C.pair_mem_rim hne,mem_ring,mem_ring]
  unfold PolygonTriangulation.BoundaryEdge
  constructor
  · rintro (he | he)
    · left
      have hv := congrArg Fin.val he
      rw [FiniteDirectedCycles.finRotate_val,Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · have hv := congrArg Fin.val he
      rw [FiniteDirectedCycles.finRotate_val] at hv
      by_cases hb : b.val+1<n
      · rw [Nat.mod_eq_of_lt hb] at hv
        omega
      · have hb' : b.val+1=n := by omega
        rw [hb',Nat.mod_self] at hv
        right
        omega
  · rintro (he | ⟨ha,hb⟩)
    · left
      apply Fin.ext
      rw [FiniteDirectedCycles.finRotate_val,Nat.mod_eq_of_lt (by omega)]
      omega
    · right
      apply Fin.ext
      rw [FiniteDirectedCycles.finRotate_val,show b.val+1=n by omega,Nat.mod_self]
      exact ha

theorem sorted_noncrossing (f g : F)
    (e d : ℕ×ℕ) (he : e∈(C.sortedFace f).edges) (hd : d∈(C.sortedFace g).edges) :
    ¬ PolygonTriangulation.Cross e d := by
  have heb := PolygonTriangulation.incident_bounds (C.sortedFace_ordered f) he
  have hdb := PolygonTriangulation.incident_bounds (C.sortedFace_ordered g) hd
  have hn := C.size_ge_three
  let a : Fin n := ⟨e.1,by omega⟩
  let b : Fin n := ⟨e.2,by omega⟩
  let x : Fin n := ⟨d.1,by omega⟩
  let y : Fin n := ⟨d.2,by omega⟩
  have hab : C.graph.Adj a b :=
    ⟨fun hh => by have := congrArg Fin.val hh; dsimp [a,b] at this; omega,
      f,(C.incident_sortedFace f a b heb.2.1).mp he⟩
  have hxy : C.graph.Adj x y :=
    ⟨fun hh => by have := congrArg Fin.val hh; dsimp [x,y] at this; omega,
      g,(C.incident_sortedFace g x y hdb.2.1).mp hd⟩
  rintro (h | h)
  · exact C.no_alternating_edges a x b y h.1 h.2.1 h.2.2 hab hxy
  · exact C.no_alternating_edges x a y b h.1 h.2.1 h.2.2 hxy hab

/-- Complete polygon triangulation, with the original face indexing and
the computed boundary order retained in the output. -/
theorem triangulates : PolygonTriangulation.Triangulates 0 (n-1) C.sortedFaces := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro t ht
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp ht
    exact C.sortedFace_ordered f
  · rintro t ht u hu e he d hd
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hu
    exact C.sorted_noncrossing f g e d he hd
  · intro hwide u v hu huv hv hbound
    have hn := C.size_ge_three
    let a : Fin n := ⟨u,by omega⟩
    let b : Fin n := ⟨v,by omega⟩
    have hr : ({a,b} : Finset (Fin n))∈C.rim := (C.rim_iff_boundary a b huv).mpr hbound
    have he := C.rim_subset hr
    change PolygonTriangulation.edgeCount C.sortedFaces a.val b.val=1
    rw [C.incident_sortedFaces_count a b huv,C.incident_count he,ite_eq_left hr]
  · intro hwide u v hu huv hv hbound
    have hn := C.size_ge_three
    let a : Fin n := ⟨u,by omega⟩
    let b : Fin n := ⟨v,by omega⟩
    have hr : ({a,b} : Finset (Fin n))∉C.rim :=
      fun hh => hbound ((C.rim_iff_boundary a b huv).mp hh)
    change PolygonTriangulation.edgeCount C.sortedFaces a.val b.val=0 ∨
      PolygonTriangulation.edgeCount C.sortedFaces a.val b.val=2
    rw [C.incident_sortedFaces_count a b huv]
    by_cases he : ({a,b} : Finset (Fin n))∈C.edges
    · right
      rw [C.incident_count he,ite_eq_right hr]
    · left
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      apply he
      exact (C.mem_edges {a,b}).mpr
        ⟨Finset.card_pair (fun hh => by
            have := congrArg Fin.val hh; dsimp [a,b] at this; omega),
          f,(Finset.mem_filter.mp hf).2⟩

theorem mem_enumerate : C.sortedFaces ∈ PolygonTriangulation.enumerate n 0 (n-1) :=
  PolygonTriangulation.enumerate_complete n 0 (n-1) C.triangulates (by omega)


end
end DiskCovering.FinitePolygonComplex.Data
