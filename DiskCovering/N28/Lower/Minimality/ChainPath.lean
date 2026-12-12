module

public import DiskCovering.N28.Lower.Minimality.CapEuler
meta import DiskCovering.N28.Lower.Minimality.CapEuler

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.ThreeChain
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization DiskCovering.N28.Lower.Minimality.TwoSideCapacity
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax DiskCovering.N28.Lower.Minimality.TwoSideCapacity Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open Geometry.Radial.BoundaryFaceOrientation
open Classification.OwnerCycleRotation (shifted next_shift)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 27 → Point} {C : BoundaryCycle d} {h16 : C.count=16}

abbrev Role := Fin 16 ⊕ Fin 2

def role (m : Fin 6) (j : Fin (count m+3)) : Role :=
  if j.val≤count m then .inl (Fin.ofNat 16 j.val) else if j.val=count m+1 then .inr 1 else .inr 0

def rolePair (m : Fin 6) (j : Fin (count m+3)) := (role m j,role m (finRotate (count m+3) j))

def rimRole (j : Fin 16) : Role × Role := (.inl j,.inl (j+1))

def backRole (m : Fin 6) : Finset (Role × Role) :=
  {(.inl (endIndex m),.inr 1),(.inr 1,.inr 0),(.inr 0,.inl 0)}

private theorem combinatorics : ∀ m : Fin 6,
    (∀ ⦃i j : Fin (count m+3)⦄,role m i=role m j → i=j) ∧
    (∀ i : Fin (count m+3),finRotate (count m+3) (finRotate (count m+3) i)≠i) ∧
    rolePair m 0=rimRole 0 ∧
    Finset.univ.image (rolePair m)=(sector m).image rimRole ∪ backRole m := by native_decide

def Filled (h16 : C.count=16) : Prop :=
  ∀ (a : Fin 16) (m : Fin 6) (p s : Fin 27), p∉unitBoundaryCells d → s∉unitBoundaryCells d → p≠s →
    VoronoiAdjacent d (owner h16 a 0) p → VoronoiAdjacent d p s →
    VoronoiAdjacent d s (owner h16 a (endIndex m)) →
    ∃ F : Finset (VoronoiFace d), boundaryEdges F sides=capBoundary h16 a m p s ∧ F.card≤count m+4 ∧
      ((sites F) \ vertices (capBoundary h16 a m p s)).card≤1

theorem every_path (hn : NormalizedCover d upperRadius) (h16 : C.count=16) : Filled h16 := by
  intro a m p s hp hs ne left middle right
  let o := owner h16 a
  let pick := fun j : Fin 2 => if j=0 then p else s
  let site : Role → Fin 27 := Sum.elim o pick
  have injective : Function.Injective site := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (o.injective he)
    · fin_cases j
      · have h : o i = p := he
        exact (hp (h ▸ C.owner_boundary (shifted h16 a i))).elim
      · have h : o i = s := he
        exact (hs (h ▸ C.owner_boundary (shifted h16 a i))).elim
    · fin_cases i
      · have h : o j = p := he.symm
        exact (hp (h ▸ C.owner_boundary (shifted h16 a j))).elim
      · have h : o j = s := he.symm
        exact (hs (h ▸ C.owner_boundary (shifted h16 a j))).elim
    · fin_cases i <;> fin_cases j <;> simp_all [site,pick]
  let pair := fun z : Role×Role => (site z.1,site z.2)
  let V : Fin (count m+3) ↪ Fin 27 := ⟨site ∘ role m,injective.comp (combinatorics m).1⟩
  have asSet : Finset.univ.image (fun i => (V i,V (finRotate (count m+3) i)))=capBoundary h16 a m p s := by
    change Finset.univ.image (pair ∘ rolePair m)=_
    rw [←Finset.image_image,(combinatorics m).2.2.2,Finset.image_union,Finset.image_image]
    rw [show pair ∘ rimRole = ring h16 a from rfl]
    simp [capBoundary,cut,backRole,pair,site,pick,o]
  have adj (i : Fin (count m+3)) : VoronoiAdjacent d (V i) (V (finRotate (count m+3) i)) := by
    have H : (V i,V (finRotate (count m+3) i))∈capBoundary h16 a m p s := by
      rw [←asSet]; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rcases Finset.mem_union.mp H with arc|back
    · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp arc
      have R := (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent C) (by omega) (shifted h16 a j)
      have E : VoronoiAdjacent d (ring h16 a j).1 (ring h16 a j).2 := by
        change VoronoiAdjacent d (C.owner (shifted h16 a j)) (C.owner (shifted h16 a (j+1)))
        rwa [next_shift] at R
      rwa [eq] at E
    · simp only [cut,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at back
      rcases back with e|e|e
      · rw [e.1,e.2]; exact right.symm
      · rw [e.1,e.2]; exact middle.symm
      · rw [e.1,e.2]; exact left.symm
  have first : (V 0,V (finRotate (count m+3) 0))=(o 0,o 1) := by
    exact congrArg pair (combinatorics m).2.2.1
  have clear : (V (finRotate (count m+3) 0),V 0)∉allEdges (Finset.univ : Finset (VoronoiFace d)) sides := by
    have h0 : (o 0,o 1)∈boundaryEdges (Finset.univ : Finset (VoronoiFace d)) sides := by
      rw [full_boundary_eq_outer C hn (by norm_num [upperRadius,upperRadiusQ])]
      refine Finset.mem_image.mpr ⟨shifted h16 a 0,Finset.mem_univ _,?_⟩
      rw [next_shift]; rfl
    rw [show (V (finRotate (count m+3) 0),V 0) = (o 1,o 0) from congrArg Prod.swap first]
    exact (Finset.mem_filter.mp h0).2
  obtain ⟨F,hF⟩ := original_cycle hn V adj (combinatorics m).2.1 clear
  let P : Patch h16 a m := ⟨p,s,hp,hs,ne,left,middle,right,F,hF.trans asSet⟩
  have fc := P.small hn
  change F.card≤count m+4 at fc
  have chi := OriginalPatch.bound F V hn hF
  have us : vertices (capBoundary h16 a m p s)⊆sites F := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    rw [←hF.trans asSet] at hz
    obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hz).1
    obtain ⟨_,_,h0,_,_,_,_,_⟩ := directed_edge_owners hn f he
    exact Finset.mem_biUnion.mpr ⟨f,hf,h0⟩
  have vcount : (vertices (capBoundary h16 a m p s)).card=count m+3 := by
    rw [vertices,←asSet,Finset.image_image]
    change (Finset.univ.image V).card=_
    rw [Finset.card_image_of_injective _ V.injective,Finset.card_univ,Fintype.card_fin]
  refine ⟨F,hF.trans asSet,fc,?_⟩
  rw [Finset.card_sdiff_of_subset us,vcount]
  omega

end
end DiskCovering.N28.Lower.Minimality.ThreeChain
