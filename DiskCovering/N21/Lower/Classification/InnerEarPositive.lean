module

public import DiskCovering.N21.Lower.Classification.InnerEarNeighbors
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkMaxDegree

@[expose] public section

/-! The two real support owners beside a true inner ear are different.
Otherwise its three actual faces close a three-neighbor interior star,
contradicting the actual irredundant-cover minimum degree. -/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink
noncomputable section

namespace TriangleLink

theorem spans {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hd : ∀ v,G.degree v=2) (a b c : V)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a)
    (eab : G.Adj a b) (ebc : G.Adj b c) (eca : G.Adj c a) :
    ∀ v,v=a ∨ v=b ∨ v=c := by
  classical
  have pair (x y z : V) (hyz : y≠z) (exy : G.Adj x y) (exz : G.Adj x z) :
      ∀ v,G.Adj x v → v=y ∨ v=z := by
    have hs : ({y,z} : Finset V)⊆G.neighborFinset x := by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with hw | hw
      · subst w
        exact (G.mem_neighborFinset x y).mpr exy
      · subst w
        exact (G.mem_neighborFinset x z).mpr exz
    have he : ({y,z} : Finset V)=G.neighborFinset x :=
      Finset.eq_of_subset_of_card_le hs (by
        rw [G.card_neighborFinset_eq_degree,hd x]
        simp [hyz])
    intro v hv
    have hm := (G.mem_neighborFinset x v).mpr hv
    rw [←he] at hm
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  let S : Finset V := {a,b,c}
  have closed {x y : V} (hx : x∈S) (hxy : G.Adj x y) : y∈S := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    rcases hx with hx | hx | hx
    · subst x
      rcases pair a b c hbc eab (G.adj_symm eca) y hxy with hy | hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr hy)
    · subst x
      rcases pair b a c hca.symm (G.adj_symm eab) ebc y hxy with hy | hy
      · exact Or.inl hy
      · exact Or.inr (Or.inr hy)
    · subst x
      rcases pair c a b hab eca (G.adj_symm ebc) y hxy with hy | hy
      · exact Or.inl hy
      · exact Or.inr (Or.inl hy)
  intro v
  have hv : v∈S := by
    by_contra hn
    obtain ⟨x,hx,y,hy,hxy⟩ := Geometry.FiniteComplex.FiniteLinkMaxDegree.exists_cross_edge G hc S
      (show a∈S by simp [S]) hn
    exact hy (closed hx hxy)
  simpa only [S,Finset.mem_insert,Finset.mem_singleton] using hv

end TriangleLink

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

/-- A real private interior cell cannot have a closed triangular link.
All three vertices and all three face witnesses are actual labels. -/
theorem no_three_face_star {v a b c : Fin D.m}
    (hv : v∉D.boundaryOwners)
    (hva : v≠a) (hvb : v≠b) (hvc : v≠c)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a)
    (f g h : D.Face)
    (hvf : v∈f.val) (haf : a∈f.val) (hbf : b∈f.val)
    (hvg : v∈g.val) (hbg : b∈g.val) (hcg : c∈g.val)
    (hvh : v∈h.val) (hch : c∈h.val) (hah : a∈h.val) : False := by
  classical
  let A : Neighbor D.center v := ⟨a,hva,D.witness f,
    D.witness_nearest f hvf,D.witness_nearest f haf⟩
  let B : Neighbor D.center v := ⟨b,hvb,D.witness f,
    D.witness_nearest f hvf,D.witness_nearest f hbf⟩
  let P : Neighbor D.center v := ⟨c,hvc,D.witness g,
    D.witness_nearest g hvg,D.witness_nearest g hcg⟩
  have hAB : A≠B := fun he=>hab (congrArg Subtype.val he)
  have hBP : B≠P := fun he=>hbc (congrArg Subtype.val he)
  have hPA : P≠A := fun he=>hca (congrArg Subtype.val he)
  have hABe : (activeLink D.center v).Adj A B :=
    (activeLink_adj_iff A B).mpr ⟨hAB,f,hvf,haf,hbf⟩
  have hBPe : (activeLink D.center v).Adj B P :=
    (activeLink_adj_iff B P).mpr ⟨hBP,g,hvg,hbg,hcg⟩
  have hPAe : (activeLink D.center v).Adj P A :=
    (activeLink_adj_iff P A).mpr ⟨hPA,h,hvh,hch,hah⟩
  have hvi : v∉unitBoundaryCells D.center := hv
  have hspan := DiskCovering.N21.Lower.Classification.TriangleLink.spans (activeLink D.center v)
    (activeLink_connected D.normalizedCover hvi)
    (activeLink_degree_two D.normalizedCover hvi)
    A B P hAB hBP hPA hABe hBPe hPAe
  have hsub : Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center v⊆({a,b,c} : Finset (Fin D.m)) := by
    intro w hw
    let W : Neighbor D.center v := ⟨w,Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hw⟩
    rcases hspan W with he | he | he <;>
      have hh := congrArg Subtype.val he <;> simp only [A,B,P,W] at hh <;>
      simp [hh]
  have hupper : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center v).card≤3 := by
    have hcard := Finset.card_le_card hsub
    simpa [hab,hbc,hca,hca.symm] using hcard
  have hlower := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four
    D.normalizedCover D.prepared.private_points v hvi
  omega

namespace ActualAngularCycle.ActualInnerEar

variable {D} {C : D.ActualAngularCycle} (E : C.ActualInnerEar)

theorem support_owners_ne :
    (C.support E.start).owner≠
      (C.support (finRotate C.cycle.length E.start)).owner := by
  classical
  intro he
  let p := D.boundary.owner (C.support E.start).owner
  have hp : p∈D.boundaryOwners := (D.owner_iff p).mpr ⟨_,rfl⟩
  have hleftp : E.leftSite≠p := fun h=>
    (Finset.mem_sdiff.mp E.left_inner).2 (h.symm ▸ hp)
  have hmidp : E.middleSite≠p := fun h=>
    (Finset.mem_sdiff.mp E.middle_inner).2 (h.symm ▸ hp)
  have hrightp : E.rightSite≠p := fun h=>
    (Finset.mem_sdiff.mp E.right_inner).2 (h.symm ▸ hp)
  have hleftright : E.leftSite≠E.rightSite := by
    intro h
    have hc := E.face.card
    rw [E.face_eq] at hc
    change ({E.leftSite,E.middleSite,E.rightSite} : Finset (Fin D.m)).card=3 at hc
    rw [h] at hc
    have hne := E.right_adjacent.1
    simp [hne,hne.symm] at hc
  apply D.no_three_face_star (C.vertex_is_interior _) E.left_adjacent.1
    E.right_adjacent.1 hmidp hleftright hrightp hleftp.symm
    E.face (C.support (finRotate C.cycle.length E.start)).outside
      (C.support E.start).outside
  · exact E.second_mem
  · exact E.first_mem
  · exact E.third_mem
  · rw [(C.support (finRotate C.cycle.length E.start)).outside_eq]
    simp []
  · rw [(C.support (finRotate C.cycle.length E.start)).outside_eq]
    simp [rightSite]
  · rw [(C.support (finRotate C.cycle.length E.start)).outside_eq,←he]
    simp [p]
  · rw [(C.support E.start).outside_eq]
    simp []
  · rw [(C.support E.start).outside_eq]
    simp [p]
  · rw [(C.support E.start).outside_eq]
    simp [leftSite]

end ActualAngularCycle.ActualInnerEar
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification

