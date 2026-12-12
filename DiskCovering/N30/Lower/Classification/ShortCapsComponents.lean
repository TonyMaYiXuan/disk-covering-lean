module

public import DiskCovering.N30.Lower.Classification.ShortCapsDouble

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Every proper short side of a physical bridge contains at most one original nonowner,
simultaneously over the 16, 17 and 18 owner layers. -/
theorem actual_capacity {i : Fin D.B} {k l : ℕ} (ht : k+l=D.B)
    (hk₀ : 0<k) (hk : k≤11) (hB : 16≤D.B ∧ D.B≤18) (hN : D.m≤30)
    (P : Bridge D i (path D i k)) (hU : D.rho<upperRadius) : (insideSites D P).card≤1 := by
  have h := large_cap_counts D ht hk hB hN P hU
  by_cases h1 : k=1
  · subst k
    simp [one_step_capacity D P]
  by_cases h2 : k=2
  · subst k
    exact two_step_capacity D P hB hN hU
  by_cases h3 : k=3
  · exact h.2.2.1 h3
  · have h4 : k=4 := by omega
    rw [h.2.1 h4]
    decide

theorem inside_neighbor {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k))
    {x y : Fin D.m} (hx : x∈insideSites D P) (hy : y∈D.interiorSites)
    (hne : y≠P.middle) (hxy : VoronoiAdjacent D.center x y) : y∈insideSites D P := by
  obtain ⟨hni,_,_⟩ := Finset.mem_filter.mp hx
  obtain ⟨f,hfx,hfy⟩ := neighbor_has_face D.normalizedCover (Finset.mem_sdiff.mp hni).2
    (mem_neighbors.mpr hxy)
  exact Finset.mem_filter.mpr ⟨hy,hne,f,inside_star D P hx f hfx,hfy⟩

/-- Both sides of the cut are unions of connected components of the genuine nonowner
graph after removal of the separator middle. -/
theorem component_membership {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k))
    {x y : InteriorVertex D.center}
    (hxy : Combinatorics.RootBlock.Avoid (adj D.center) (⟨P.middle,P.inside⟩ : InteriorVertex D.center) x y) :
    x.val∈insideSites D P ↔ y.val∈insideSites D P := by
  have go {u v : InteriorVertex D.center}
      (h : Combinatorics.RootBlock.Avoid (adj D.center) (⟨P.middle,P.inside⟩ : InteriorVertex D.center) u v) :
      u.val∈insideSites D P → v.val∈insideSites D P := by
    have move (a b : InteriorVertex D.center)
        (e : Combinatorics.RootBlock.edgeWithout (adj D.center) (⟨P.middle,P.inside⟩ : InteriorVertex D.center) a b)
        (ha : a.val∈insideSites D P) : b.val∈insideSites D P :=
      inside_neighbor D P ha b.property (fun he => e.2.1 (Subtype.ext he)) e.2.2
    have hp := h.2.2
    clear h
    induction hp with
    | refl => exact id
    | tail hstep e ih => exact fun hm => move _ _ e (ih hm)
  exact ⟨go hxy,go (Combinatorics.RootBlock.Avoid.symm (adj D.center) (adj_symm D.center) hxy)⟩

/-- If a physical short cap contains x, its only possible nonowner neighbor is its own
separator middle. The statement concerns all actual Voronoi neighbors of x. -/
theorem inside_only_parent {i : Fin D.B} {k l : ℕ} (ht : k+l=D.B)
    (hk₀ : 0<k) (hk : k≤11) (hB : 16≤D.B ∧ D.B≤18) (hN : D.m≤30)
    (P : Bridge D i (path D i k)) (hU : D.rho<upperRadius)
    {x y : Fin D.m} (hx : x∈insideSites D P) (hy : y∈D.interiorSites)
    (hxy : VoronoiAdjacent D.center x y) : y=P.middle := by
  by_contra hne
  exact hxy.1 (Finset.card_le_one_iff.mp (actual_capacity D ht hk₀ hk hB hN P hU)
    hx (inside_neighbor D P hx hy hne hxy))

/-- An internal component of size at least two avoids the short side of every genuine
two-edge cut at its removed vertex. The actual Voronoi diagram supplies its pointwise bound. -/
theorem large_component_long_side {i : Fin D.B} {k l : ℕ} (ht : k+l=D.B)
    (hk₀ : 0<k) (hk : k≤11) (hB : 16≤D.B ∧ D.B≤18) (hN : D.m≤30)
    (P : Bridge D i (path D i k)) (hU : D.rho<upperRadius)
    {x y : InteriorVertex D.center} (hne : x≠y)
    (hw : Combinatorics.RootBlock.Avoid (adj D.center) (⟨P.middle,P.inside⟩ : InteriorVertex D.center) x y) :
    x.val∉insideSites D P := by
  intro hx
  exact hne (Subtype.ext (Finset.card_le_one_iff.mp (actual_capacity D ht hk₀ hk hB hN P hU)
    hx ((component_membership D P hw).mp hx)))

end
end DiskCovering.N30.Lower.Classification.ShortCaps
