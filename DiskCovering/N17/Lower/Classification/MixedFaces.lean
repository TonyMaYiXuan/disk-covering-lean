module

public import DiskCovering.N17.Lower.Classification.InnerEuler
public import DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence

@[expose] public section

/-! The actual mixed-face dual, before any fan restriction or guard count.

The face and edge types below are subtypes of the original geometric
Voronoi data.  In particular a face retains its original circumcenter.
The two-regularity theorem does not assume that guards are distinct, that
fan lengths are positive, or that the competitor has a symmetry.
-/

namespace DiskCovering.N17.Lower.Classification.PreparedCover
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi
open Geometry.FiniteComplex.FiniteLinkEuler
open Geometry.FiniteComplex.FiniteTwoIncidence
open scoped Classical

noncomputable section

variable {ρ : ℝ} (G : PreparedCover ρ)

def IsMixedFace (f : G.Face) : Prop :=
  (∃ v ∈ f.val, G.InnerSite v) ∧ (∃ v ∈ f.val, ¬ G.InnerSite v)

abbrev MixedFace := {f : G.Face // G.IsMixedFace f}

/-- Ordered only by colour: the first endpoint is the original outer site,
the second the original inner site.  This is not a geometric ordering. -/
abbrev MixedEdge := {p : Fin 17 × Fin 17 //
  ¬ G.InnerSite p.1 ∧ G.InnerSite p.2 ∧
    (actualLinkSkeleton G.centers).Adj p.1 p.2}

def mixedIncident (f : G.MixedFace) : Finset G.MixedEdge :=
  Finset.univ.filter (fun e => e.val.1 ∈ f.val.val ∧ e.val.2 ∈ f.val.val)

theorem mem_mixedIncident (f : G.MixedFace) (e : G.MixedEdge) :
    e ∈ G.mixedIncident f ↔ e.val.1 ∈ f.val.val ∧ e.val.2 ∈ f.val.val := by
  simp only [mixedIncident,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mixed_edge_ne (e : G.MixedEdge) : e.val.1 ≠ e.val.2 := e.property.2.2.ne

def mixedEdgeSym (e : G.MixedEdge) : Sym2 (Fin 17) := s(e.val.1,e.val.2)

theorem mixedEdgeSym_injective : Function.Injective G.mixedEdgeSym := by
  intro e d h
  change s(e.val.1,e.val.2) = s(d.val.1,d.val.2) at h
  rcases Sym2.eq_iff.mp h with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · exact Subtype.ext (Prod.ext h₀ h₁)
  · exact False.elim (e.property.1 (by simpa only [h₀] using d.property.2.1))

theorem mixed_face_pair_adj (f : G.Face) {b v : Fin 17}
    (hb : b ∈ f.val) (hv : v ∈ f.val)
    (hbout : ¬ G.InnerSite b) (hvin : G.InnerSite v) :
    (actualLinkSkeleton G.centers).Adj b v := by
  have hne : b ≠ v := by rintro rfl; exact hbout hvin
  apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
    (f.linkTriangle_valid G.normalized.no_three_collinear) hne
  · simpa only [f.linkTriangle_vertices] using hb
  · simpa only [f.linkTriangle_vertices] using hv

/-- The two possible colour counts are exactly (one outer, two inner) and
(two outer, one inner).  In either case the original BI-edge count is two. -/
theorem mixed_face_two (f : G.MixedFace) : (G.mixedIncident f).card = 2 := by
  classical
  let B := f.val.val.filter (fun v => ¬ G.InnerSite v)
  let I := f.val.val.filter G.InnerSite
  have hdisj : Disjoint B I := by
    apply Finset.disjoint_left.mpr
    intro v hb hi
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hi).2
  have hunion : B ∪ I = f.val.val := by
    ext v
    simp only [B,I,Finset.mem_union,Finset.mem_filter]
    tauto
  have hsum : B.card + I.card = 3 := by
    rw [← Finset.card_union_of_disjoint hdisj,hunion,f.val.card]
  have hB : 0 < B.card := by
    obtain ⟨v,hv,hout⟩ := f.property.2
    exact Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hout⟩⟩
  have hI : 0 < I.card := by
    obtain ⟨v,hv,hin⟩ := f.property.1
    exact Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hin⟩⟩
  let e : {e // e ∈ G.mixedIncident f} ≃ (↥B × ↥I) :=
    { toFun := fun e =>
        (⟨e.val.val.1,Finset.mem_filter.mpr
          ⟨((G.mem_mixedIncident f e.val).mp e.property).1,e.val.property.1⟩⟩,
         ⟨e.val.val.2,Finset.mem_filter.mpr
          ⟨((G.mem_mixedIncident f e.val).mp e.property).2,e.val.property.2.1⟩⟩)
      invFun := fun p =>
        ⟨⟨(p.1.val,p.2.val),(Finset.mem_filter.mp p.1.property).2,
          (Finset.mem_filter.mp p.2.property).2,
          G.mixed_face_pair_adj f.val (Finset.mem_filter.mp p.1.property).1
            (Finset.mem_filter.mp p.2.property).1
            (Finset.mem_filter.mp p.1.property).2
            (Finset.mem_filter.mp p.2.property).2⟩,
          (G.mem_mixedIncident f _).mpr
            ⟨(Finset.mem_filter.mp p.1.property).1,
              (Finset.mem_filter.mp p.2.property).1⟩⟩
      left_inv := by intro x; apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := by intro p; apply Prod.ext <;> apply Subtype.ext <;> rfl }
  have hc : (G.mixedIncident f).card = B.card * I.card := by
    simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_congr e
  have hcounts : (B.card = 1 ∧ I.card = 2) ∨ (B.card = 2 ∧ I.card = 1) := by omega
  rcases hcounts with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;> simpa [h₀,h₁] using hc

theorem mixed_edge_nonboundary (e : G.MixedEdge) :
    ¬ G.BoundaryPair e.val.1 e.val.2 := by
  rintro ⟨p,hunit,_,hcell⟩
  apply e.property.2.1
  simp only [InnerSite,unitBoundaryCells,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨p,hunit,hcell⟩

/-- Every real BI edge has exactly its two original mixed faces. -/
theorem mixed_edge_two (e : G.MixedEdge) :
    (Finset.univ.filter (fun f : G.MixedFace => e ∈ G.mixedIncident f)).card = 2 := by
  classical
  let Q := Finset.univ.filter (fun f : G.Face =>
    e.val.1 ∈ f.val ∧ e.val.2 ∈ f.val)
  have hq : Q.card = 2 := by
    have hc := G.nonboundary_pair_card_two e.property.2.2 (G.mixed_edge_nonboundary e)
    rw [← actualLink_pair_faces_card G.centers e.val.1 e.val.2 (G.mixed_edge_ne e)] at hc
    have hne := G.mixed_edge_ne e
    have heq : (Finset.univ.filter (fun f : G.Face =>
        s(e.val.1,e.val.2) ∈ f.linkTriangle.edges)) = Q := by
      ext f
      simp [Q,Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_edge,hne]
    rw [heq] at hc
    exact hc
  let equiv : {f : G.MixedFace // e ∈ G.mixedIncident f} ≃ ↥Q :=
    { toFun := fun f => ⟨f.val.val,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(G.mem_mixedIncident f.val e).mp f.property⟩⟩
      invFun := fun f =>
        ⟨⟨f.val,
          ⟨e.val.2,(Finset.mem_filter.mp f.property).2.2,e.property.2.1⟩,
          ⟨e.val.1,(Finset.mem_filter.mp f.property).2.1,e.property.1⟩⟩,
          (G.mem_mixedIncident _ e).mpr (Finset.mem_filter.mp f.property).2⟩
      left_inv := by intro f; apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := by intro f; rfl }
  have hcard := Fintype.card_congr equiv
  have hleft : Fintype.card {f : G.MixedFace // e ∈ G.mixedIncident f} =
      (Finset.univ.filter (fun f : G.MixedFace => e ∈ G.mixedIncident f)).card :=
    Fintype.card_of_subtype _ (by simp)
  rw [hleft,Fintype.card_coe,hq] at hcard
  exact hcard

theorem mixed_one_shared (f g : G.MixedFace) (hfg : f ≠ g)
    (e : G.MixedEdge) (hef : e ∈ G.mixedIncident f) (heg : e ∈ G.mixedIncident g)
    (d : G.MixedEdge) (hdf : d ∈ G.mixedIncident f) (hdg : d ∈ G.mixedIncident g) :
    e = d := by
  by_contra hne
  have hfgn : f.val ≠ g.val := fun h => hfg (Subtype.ext h)
  have hed : G.mixedEdgeSym e ≠ G.mixedEdgeSym d :=
    fun h => hne (G.mixedEdgeSym_injective h)
  apply actualLink_unique_face_of_two_edges G.normalized.no_three_collinear
    f.val g.val (G.mixedEdgeSym e) (G.mixedEdgeSym d) hfgn hed
  · exact (f.val.linkTriangle_edge _ _).mpr
      ⟨G.mixed_edge_ne e,(G.mem_mixedIncident f e).mp hef⟩
  · exact (g.val.linkTriangle_edge _ _).mpr
      ⟨G.mixed_edge_ne e,(G.mem_mixedIncident g e).mp heg⟩
  · exact (f.val.linkTriangle_edge _ _).mpr
      ⟨G.mixed_edge_ne d,(G.mem_mixedIncident f d).mp hdf⟩
  · exact (g.val.linkTriangle_edge _ _).mpr
      ⟨G.mixed_edge_ne d,(G.mem_mixedIncident g d).mp hdg⟩

def mixedSystem : Geometry.FiniteComplex.FiniteTwoIncidence.System G.MixedFace G.MixedEdge where
  incident := G.mixedIncident
  face_two := G.mixed_face_two
  edge_two := G.mixed_edge_two
  one_shared := G.mixed_one_shared

abbrev mixedGraph := G.mixedSystem.graph

theorem mixed_degree_two (f : G.MixedFace) : G.mixedGraph.degree f = 2 :=
  G.mixedSystem.degree_two f

/-- No scope loss at the cycle step: once the independently proved actual
connectivity is supplied, every original mixed face is listed exactly once. -/
theorem mixed_complete_cycle (hconn : G.mixedGraph.Connected) :
    ∃ xs : List G.MixedFace, xs.Nodup ∧ xs.length = Fintype.card G.MixedFace ∧
      3 ≤ xs.length ∧ (∀ f, f ∈ xs) ∧
      ∀ f g, G.mixedGraph.Adj f g ↔
        s(f,g) ∈ (Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map
          (fun fg => s(fg.1,fg.2)) :=
  G.mixedSystem.complete_cycle hconn

end
end DiskCovering.N17.Lower.Classification.PreparedCover
