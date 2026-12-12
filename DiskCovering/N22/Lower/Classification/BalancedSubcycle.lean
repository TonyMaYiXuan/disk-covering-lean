module

public import DiskCovering.N22.Lower.Classification.FillingGraphs

@[expose] public section

/-! A nonempty balanced subset of one simple directed cycle is the whole
cycle.  The second lemma supplies nonemptiness of an actual face boundary
from its proved free-edge property. -/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

theorem balanced_subcycle_eq {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (V×V)} (c : SimpleCycle E) (H : Finset (V×V))
    (hsub : H⊆c.edges) (hbal : Balanced H) (hne : H.Nonempty) : H=c.edges := by
  let edge := fun i : Fin c.length => (c.vertex i,c.vertex (finRotate c.length i))
  have hout (i : Fin c.length) : H.filter (fun e => e.1=c.vertex i)=
      if edge i∈H then {edge i} else ∅ := by
    ext e
    by_cases hi : edge i∈H
    · rw [ite_eq_left hi]
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨he,hev⟩
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hsub he)
        have hj : j=i := c.vertex_injective hev
        subst j
        rfl
      · rintro rfl
        exact ⟨hi,rfl⟩
    · rw [ite_eq_right hi]
      simp only [Finset.mem_filter,Finset.notMem_empty,iff_false,not_and]
      intro he hev
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hsub he)
      have hj : j=i := c.vertex_injective hev
      subst j
      exact hi he
  have hin (i : Fin c.length) :
      H.filter (fun e => e.2=c.vertex (finRotate c.length i))=
        if edge i∈H then {edge i} else ∅ := by
    ext e
    by_cases hi : edge i∈H
    · rw [ite_eq_left hi]
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨he,hev⟩
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hsub he)
        have hj : j=i := (finRotate c.length).injective (c.vertex_injective hev)
        subst j
        rfl
      · rintro rfl
        exact ⟨hi,rfl⟩
    · rw [ite_eq_right hi]
      simp only [Finset.mem_filter,Finset.notMem_empty,iff_false,not_and]
      intro he hev
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hsub he)
      have hj : j=i := (finRotate c.length).injective (c.vertex_injective hev)
      subst j
      exact hi he
  have hstep (i : Fin c.length) : (edge i∈H)=(edge (finRotate c.length i)∈H) := by
    apply propext
    have h := hbal (c.vertex (finRotate c.length i))
    change (H.filter (fun e => e.1=c.vertex (finRotate c.length i))).card=
      (H.filter (fun e => e.2=c.vertex (finRotate c.length i))).card at h
    rw [hout,hin] at h
    constructor
    · intro hi
      by_contra hn
      rw [ite_eq_right hn,ite_eq_left hi] at h
      simp at h
    · intro hn
      by_contra hi
      rw [ite_eq_left hn,ite_eq_right hi] at h
      simp at h
  have hconstant := constant_of_finRotate c.length_pos (fun i => edge i∈H) hstep
  obtain ⟨e,he⟩ := hne
  obtain ⟨j,_,hej⟩ := Finset.mem_image.mp (hsub he)
  have hj : edge j∈H := by simpa only [edge,hej] using he
  have hzero : edge ⟨0,c.length_pos⟩∈H := hconstant j ▸ hj
  apply Finset.Subset.antisymm hsub
  intro a ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  exact (hconstant i).symm ▸ hzero

theorem ActualFace.positiveEdges_no_reverse {m : ℕ} {centers : Fin m → Point}
    (f : ActualFace centers) (e : Fin m×Fin m) (he : e∈Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges f) :
    e.swap∉Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges f := by
  rcases e with ⟨x,y⟩
  have hd := Geometry.UnitDiskVoronoi.VoronoiFace.positive_labels f
  simp only [Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges,Finset.mem_insert,Finset.mem_singleton,
    Prod.mk.injEq,Prod.swap_prod_mk] at he ⊢
  aesop

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem actual_boundary_nonempty (F : Finset D.Face) (hF : F.Nonempty) :
    (actualDirectedBoundary F).Nonempty := by
  obtain ⟨i,j,hij,hcard⟩ := actual_faces_have_free_edge D.distinct
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three F hF
  obtain ⟨f,hf,hunique⟩ := Finset.card_eq_one_iff_existsUnique.mp hcard
  have hfF := (Finset.mem_filter.mp hf).1
  have hif := (Finset.mem_filter.mp hf).2.1
  have hjf := (Finset.mem_filter.mp hf).2.2
  have hmake (e : Fin D.m×Fin D.m) (he : e∈f.positiveEdges)
      (hpair : s(e.1,e.2)=s(i,j)) : e∈actualDirectedBoundary F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨f,hfF,he⟩,?_⟩
    intro hrev
    obtain ⟨g,hg,hge⟩ := Finset.mem_biUnion.mp hrev
    obtain ⟨_,_,_,_,h1,h2,_,_⟩ :=
      g.positive_edge_side D.prepared.general_position.no_three e.swap hge
    have hpairg : i∈g.val ∧ j∈g.val := by
      rcases Sym2.eq_iff.mp hpair with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact ⟨ha ▸ h2,hb ▸ h1⟩
      · exact ⟨hb ▸ h1,ha ▸ h2⟩
    have hgf : g=f := hunique g (Finset.mem_filter.mpr ⟨hg,hpairg⟩)
    subst g
    exact DiskCovering.N22.Lower.Classification.ActualFace.positiveEdges_no_reverse f e he hge
  rcases (f.positive_edge_iff_pair (i,j) hij).mpr ⟨hif,hjf⟩ with h | h
  · exact ⟨(i,j),hmake (i,j) h rfl⟩
  · exact ⟨(j,i),hmake (j,i) h (by simp only [Sym2.eq_swap])⟩

end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification
