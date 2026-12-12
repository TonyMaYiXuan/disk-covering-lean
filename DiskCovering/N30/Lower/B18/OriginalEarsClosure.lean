module

public import DiskCovering.N30.Lower.B18.OriginalEars

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OriginalEars
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- An intermediate owner has no original face on the far side of the OO chord.
This follows by propagation on its connected boundary Voronoi link. -/
theorem inside_star {i : Fin D.B} {k t : ℕ}
    (edge : VoronoiAdjacent D.center (O D i) (vertex D i k)) (diag : Classification.OwnerChord.Internal D edge)
    (hk : k<D.B) (ht0 : 0<t) (htt : t<k) (f : D.Face)
    (hf : vertex D i t∈f.val) : f∈Classification.OwnerChord.cap D edge := by
  let j := path D i t
  let z := D.boundary.owner j
  have inj := path_injOn D i (k:=k+1) (by omega)
  have distinct {a b : ℕ} (ha : a≤k) (hb : b≤k) (hn : a≠b) :
      D.boundary.owner (path D i a)≠D.boundary.owner (path D i b) := fun h=>hn
    (inj (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (D.boundary.owner_injective h))
  have za : z≠D.boundary.owner i := distinct (by omega) (by omega : 0≤k) (by omega)
  have zb : z≠D.boundary.owner (path D i k) := distinct (by omega) le_rfl (by omega)
  let marked := fun u : Neighbor D.center z => ∃g∈Classification.OwnerChord.cap D edge,z∈g.val ∧ u.val∈g.val
  have transfer (u : Neighbor D.center z) (f g : D.Face) (hs : f∈Classification.OwnerChord.cap D edge)
      (h₁ : z∈f.val) (h₂ : u.val∈f.val) (h₃ : z∈g.val) (h₄ : u.val∈g.val) : g∈Classification.OwnerChord.cap D edge := by
    let e := edgeOfAdjacent u.property
    have tf : touch f e := Finset.insert_subset_iff.mpr ⟨h₁,Finset.singleton_subset_iff.mpr h₂⟩
    have tg : touch g e := Finset.insert_subset_iff.mpr ⟨h₃,Finset.singleton_subset_iff.mpr h₄⟩
    have ze : z∈e.val := Finset.mem_insert_self _ _
    by_cases out : ∃v,e=outerRod D v
    · obtain ⟨v,hv⟩ := out
      rw [hv] at tf tg
      have fg := common_outer_impossible D v (tf (Finset.mem_insert_self _ _)) (tf (by simp [outerRod,edgeOfAdjacent]))
        (tg (Finset.mem_insert_self _ _)) (tg (by simp [outerRod,edgeOfAdjacent]))
      exact fg ▸ hs
    · have other : e≠edgeOfAdjacent edge:=by
        intro h
        rw [h] at ze
        rcases Finset.mem_insert.mp ze with H|H
        · exact za H
        · exact zb (Finset.mem_singleton.mp H)
      have a0 : arcChain D i k e=0 := by
        simp only [arcChain,Finset.sum_apply]
        exact Finset.sum_eq_zero (fun u _ => ite_eq_right (fun h=>out ⟨_,h⟩))
      have zero : edgeCoefficient (Classification.OwnerChord.weights D edge) e=0 := by
        rw [Classification.OwnerChord.coefficients];change arcChain D i k e+atom (edgeOfAdjacent edge) e=0
        simp [atom,a0,other]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        nonzero_across_edge D.normalizedCover _ e zero tf tg (Finset.mem_filter.mp hs).2⟩
  have er := Classification.OwnerChord.arc_mem D edge diag hk.le j (Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr htt,rfl⟩ :
    j∈steps D i k)
  obtain ⟨g,hg,eg⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp er).1
  obtain ⟨_,_,hz,hy,ne,_⟩ := directed_edge_owners D.normalizedCover g eg
  let start : Neighbor D.center z := ⟨D.boundary.owner (D.boundary.next j),original_pair D ne hz hy⟩
  have hs : marked start := ⟨g,hg,hz,hy⟩
  have reaches (v : Neighbor D.center z) : marked v := by
    have h := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.activeLink_connected D.boundary D.normalizedCover D.rho_half j).preconnected start v
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact hs
    | @tail a b hp e ih =>
      obtain ⟨_,g,hzg,hag,hbg⟩ := (activeLink_adj_iff a b).mp e
      obtain ⟨f,hc,hzf,haf⟩ := ih
      exact ⟨g,transfer a f g hc hzf haf hzg hag,hzg,hbg⟩
  obtain ⟨v,hv,vz,_⟩ := face_exists_third_label f z z
  let u : Neighbor D.center z := ⟨v,original_pair D vz.symm hf hv⟩
  obtain ⟨g,hg,hzg,hvg⟩ := reaches u
  exact transfer u g f hg hzg hvg hf hv

end
end DiskCovering.N30.Lower.B18.OriginalEars
