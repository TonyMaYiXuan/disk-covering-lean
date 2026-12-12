module

public import DiskCovering.N28.Lower.Minimality.ShortArc
public import DiskCovering.N28.Lower.B16.OuterBand
public import DiskCovering.N28.Lower.Minimality.Routes16
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.ThreeChain
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open DiskCovering.N28.Lower.Minimality.TwoSideCapacity (sides corner_of_edge owner)
open Classification.OwnerCycleRotation (shifted)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 27 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

def Around (x y : Fin 27) : Prop := ∃ i : Fin A.rim.size,
  (x=A.rim.vertex i ∧ y=A.rim.vertex (finRotate A.rim.size i)) ∨
  (y=A.rim.vertex i ∧ x=A.rim.vertex (finRotate A.rim.size i))

theorem Around.symm {x y : Fin 27} (h : Around A x y) : Around A y x := by
  obtain ⟨i,h⟩ := h
  exact ⟨i,h.symm⟩

theorem mixed (Q : originalBlock A.root=interiorSites d) {f : VoronoiFace d} {x y : Fin 27}
    (diff : x≠y) (hx : x∈f.val) (hy : y∈f.val) (ix : x∈interiorSites d) (iy : y∈interiorSites d)
    (outside : ¬ f.val⊆interiorSites d) : Around A x y := by
  rcases A.exterior_cases Q f (Q.symm ▸ outside) with all|⟨i,eq⟩|⟨i,j,eq⟩
  · exact (mem_interiorSites.mp ix (all hx)).elim
  · have xpair := Finset.mem_inter.mpr ⟨hx,ix⟩
    have ypair := Finset.mem_inter.mpr ⟨hy,iy⟩
    rw [←eq,A.outer_two_shell] at xpair ypair
    simp only [Finset.mem_insert,Finset.mem_singleton] at xpair ypair
    exact ⟨i,by rcases xpair with h|h <;> rcases ypair with k|k <;> grind⟩
  · have xi := Finset.mem_inter.mpr ⟨hx,ix⟩
    have yi := Finset.mem_inter.mpr ⟨hy,iy⟩
    rw [←eq,A.middle_one_shell Q,Finset.mem_singleton] at xi yi
    exact (diff (xi.trans yi.symm)).elim

/-- The vertex at the tip is incident to both original rim edges and to
the same original inner triangle as the chord endpoints. -/
def Ear (p s : Fin 27) : Prop := ∃ t : Fin 27, Around A p t ∧ Around A t s ∧
  ∃ f : VoronoiFace d, f.val={p,s,t}

theorem Ear.symm {p s : Fin 27} (h : Ear A p s) : Ear A s p := by
  obtain ⟨t,pt,ts,f,hf⟩ := h
  exact ⟨t,Around.symm A ts,Around.symm A pt,f,by rw [hf]; ext k; simp; tauto⟩

private theorem only_pair {h16 : C.count=16} {a : Fin 16} {m : Fin 6} {p s x y : Fin 27}
    (ix : x∉unitBoundaryCells d) (iy : y∉unitBoundaryCells d)
    (edge : (x,y)∈capBoundary h16 a m p s) : x=s ∧ y=p := by
  rcases Finset.mem_union.mp edge with arc|back
  · obtain ⟨i,_,h⟩ := Finset.mem_image.mp arc
    have hi : owner h16 a i = x := congrArg Prod.fst h
    exact (ix (hi ▸ C.owner_boundary (shifted h16 a i))).elim
  · simp only [cut,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at back
    rcases back with h|h|h
    · exact (ix (h.1.symm ▸ C.owner_boundary (shifted h16 a (endIndex m)))).elim
    · exact h
    · exact (iy (h.2.symm ▸ C.owner_boundary (shifted h16 a 0))).elim

private theorem only_vertex {h16 : C.count=16} {a : Fin 16} {m : Fin 6} {p s x : Fin 27}
    (ix : x∉unitBoundaryCells d) (hx : x∈vertices (capBoundary h16 a m p s)) : x=p ∨ x=s := by
  obtain ⟨⟨u,v⟩,w,rfl⟩ := Finset.mem_image.mp hx
  rcases Finset.mem_union.mp w with arc|back
  · obtain ⟨i,_,h⟩ := Finset.mem_image.mp arc
    have hi : owner h16 a i = u := congrArg Prod.fst h
    exact (ix (hi ▸ C.owner_boundary (shifted h16 a i))).elim
  · simp only [cut,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at back
    rcases back with h|h|h
    · exact (ix (h.1.symm ▸ C.owner_boundary (shifted h16 a (endIndex m)))).elim
    · exact Or.inr h.1
    · exact Or.inl h.1

private theorem ear_of_cap (hn : NormalizedCover d upperRadius) (Q : originalBlock A.root=interiorSites d)
    {p s : Fin 27} (hp : p∈interiorSites d) (hs : s∈interiorSites d) (ne : p≠s)
    (notrim : ¬Around A p s) (cap : CapAt (C:=C) p s) : Ear A p s := by
  obtain ⟨h16,a,m,F,bdy,small⟩ := cap
  let B := capBoundary h16 a m p s
  let extra := sites F \ vertices B
  have start : (s,p)∈boundaryEdges F sides := by rw [bdy]; exact Finset.mem_union_right _ (by simp [cut])
  obtain ⟨f,hf,sp⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp start).1
  obtain ⟨t,K⟩ := corner_of_edge hn f sp
  have sf : s∈f.val := by rw [K.vertices]; simp
  have pf : p∈f.val := by rw [K.vertices]; simp
  have tf : t∈f.val := by rw [K.vertices]; simp
  have inside : f.val⊆interiorSites d := by
    by_contra branch
    exact notrim (mixed A Q ne pf sf hp hs branch)
  have it := inside tf
  have tE : t∈extra := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨f,hf,tf⟩,fun h =>
    (only_vertex (mem_interiorSites.mp it) h).elim K.ab.symm K.ib.symm⟩
  have unique (g : VoronoiFace d) (hg : g∈F) (hi : g.val⊆interiorSites d) : g=f := by
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le _ (by rw [f.card,g.card])
    intro x hx
    by_cases xB : x∈vertices B
    · rcases only_vertex (mem_interiorSites.mp (hi hx)) xB with eq|eq
      · exact eq.symm ▸ pf
      · exact eq.symm ▸ sf
    · have xE : x∈extra := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨g,hg,hx⟩,xB⟩
      have eq := Finset.card_le_one.mp small x xE t tE
      exact eq.symm ▸ tf
  have side {x y : Fin 27} (xy : (x,y)∈sides f) (diff : x≠y) (ix : x∈interiorSites d)
      (iy : y∈interiorSites d) (notcut : ¬(x=s ∧ y=p)) : Around A x y := by
    have all : (x,y)∈allEdges F sides := Finset.mem_biUnion.mpr ⟨f,hf,xy⟩
    have rev : (y,x)∈allEdges F sides := by
      by_contra no
      have boundary : (x,y)∈boundaryEdges F sides := Finset.mem_filter.mpr ⟨all,no⟩
      rw [bdy] at boundary
      exact notcut (only_pair (mem_interiorSites.mp ix) (mem_interiorSites.mp iy) boundary)
    obtain ⟨g,hg,back⟩ := Finset.mem_biUnion.mp rev
    obtain ⟨_,_,yg,xg,_,_,_,_⟩ := directed_edge_owners hn g back
    apply mixed A Q diff xg yg ix iy
    intro hi
    exact Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse hn f xy ((unique g hg hi) ▸ back)
  refine ⟨t,side (by rw [K.edges]; simp) K.ab hp it (fun h => ne h.1),
    side (by rw [K.edges]; simp) K.ib.symm it hs (fun h => K.ib h.1.symm),f,?_⟩
  rw [K.vertices]; ext x; simp; tauto

def OnlyEars : Prop := ∀ i j : Fin A.rim.size, VoronoiAdjacent d (A.rim.vertex i) (A.rim.vertex j) →
  Around A (A.rim.vertex i) (A.rim.vertex j) ∨ Ear A (A.rim.vertex i) (A.rim.vertex j)

theorem shell_chords (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d σ)
    (hp : PrivateWitnesses d σ) (h16 : C.count=16) (Q : originalBlock A.root=interiorSites d) : OnlyEars A := by
  intro i j ij
  let v := A.rim.vertex
  have interior (k : Fin A.rim.size) : v k∈interiorSites d :=
    originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem k)).1
  have support (k : Fin A.rim.size) : VoronoiAdjacent d (v k) (C.owner (A.supportOwner k)) := by
    have ou := C.owner_boundary (A.supportOwner k)
    have ne : v k≠C.owner (A.supportOwner k) := fun h => mem_interiorSites.mp (interior k) (h.symm ▸ ou)
    let f := A.rim.outsideFace k
    have vx : v k∈f.val := by dsimp [f]; rw [A.rim.outside_vertices]; simp [v]
    have ax : C.owner (A.supportOwner k)∈f.val := by dsimp [f]; rw [A.rim.outside_vertices,A.supportOwner_eq]; simp
    exact ⟨ne,f.witness,f.witness_mem hn.no_three_collinear _ vx,f.witness_mem hn.no_three_collinear _ ax⟩
  by_cases around : Around A (v i) (v j)
  · exact Or.inl around
  apply Or.inr
  have different : A.supportOwner i≠A.supportOwner j := by
    intro eq
    have edge := support i
    rw [eq] at edge
    obtain ⟨f,hf⟩ := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face hs hp ij (support j) edge.symm
    apply around
    apply mixed A Q ij.1 (by rw [hf]; simp) (by rw [hf]; simp) (interior i) (interior j)
    intro sub
    exact mem_interiorSites.mp (sub (by rw [hf]; simp)) (C.owner_boundary (A.supportOwner j))
  rcases short_cap hn h16 (mem_interiorSites.mp (interior i)) (mem_interiorSites.mp (interior j))
    ij.1 different (support i).symm ij (support j) with cap|cap
  · exact ear_of_cap A hn Q (interior i) (interior j) ij.1 around cap
  · exact Ear.symm A (ear_of_cap A hn Q (interior j) (interior i) ij.1.symm (fun h => around (Around.symm A h)) cap)

end
end DiskCovering.N28.Lower.Minimality.ThreeChain
