module

public import DiskCovering.N28.Lower.B15.CapFaces
meta import DiskCovering.N28.Lower.B15.CapFaces

@[expose] public section

namespace DiskCovering.N28.Lower.B15.CapFaces
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Minimality.TwoSideCapacity Minimality.ThreeChain DiskCovering.N28.Lower.B15.CapContour
open DiskCovering.N28.Lower.B15.CapPrices (Row)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d} {h15 : C.count=15}

abbrev Role := Fin 15 ⊕ Fin 2
def size (r : Row) := DiskCovering.N28.Lower.B15.CapPrices.m r + DiskCovering.N28.Lower.B15.CapPrices.k r
instance (r : Row) : NeZero (size r) := ⟨by fin_cases r <;> decide⟩
def slot (r : Row) (j : Fin (size r)) : Role :=
  if j.val≤DiskCovering.N28.Lower.B15.CapPrices.m r then .inl (Fin.ofNat 15 j.val)
  else if r.val<3 ∨ j.val≠DiskCovering.N28.Lower.B15.CapPrices.m r+1 then .inr 0 else .inr 1
def sidesOf (r : Row) (j : Fin (size r)) := (slot r j,slot r (finRotate (size r) j))
def edgeRole (j : Fin 15) : Role × Role := (.inl j,.inl (j+1))
def endRole (r : Row) : Finset (Role×Role) := back r (.inl 0) (.inr 0) (.inr 1) (.inl (DiskCovering.N28.Lower.B15.CapContour.endIndex (width r)))
def interiorLimit (r : Row) : Nat := ![1,1,0,2,2,2,2,2] r
private theorem finite : ∀ r : Row,
    (∀ ⦃i j : Fin (size r)⦄,slot r i=slot r j → i=j) ∧
    (∀ i : Fin (size r),finRotate (size r) (finRotate (size r) i)≠i) ∧
    sidesOf r 0=edgeRole 0 ∧ Finset.univ.image (sidesOf r)=
      (DiskCovering.N28.Lower.B15.CapContour.sector (width r)).image edgeRole ∪ endRole r := by native_decide

/-- The original face set on the directed short boundary side contains at
most the tabulated number of actual non-boundary vertices. -/
theorem filled {r : Row} {a : Fin 15} (P : Path h15 a r) (hn : NormalizedCover d upperRadius) :
    ∃ F : Finset (VoronoiFace d), boundaryEdges F sides=boundary h15 a r P.p P.s ∧
      F.card<39-DiskCovering.N28.Lower.B15.CapPrices.outsideCount r ∧
      ((sites F) \ vertices (boundary h15 a r P.p P.s)).card ≤ interiorLimit r := by
  let o := ow h15 a
  let pick (i : Fin 2) := if i=0 then P.p else P.s
  let site : Role→Fin 28 := Sum.elim o pick
  have own_mem (i : Fin 15) : o i ∈ unitBoundaryCells d :=
    C.owner_boundary ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map i)
  have pick_interior (j : Fin 2) : pick j ∉ unitBoundaryCells d := by
    fin_cases j
    · exact P.innerP
    · exact P.innerS
  have injective : Function.Injective site := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (o.injective he)
    · change o i = pick j at he
      exact (pick_interior j (he ▸ own_mem i)).elim
    · change pick i = o j at he
      exact (pick_interior i (he.symm ▸ own_mem j)).elim
    · change pick i = pick j at he
      have distinct := P.distinct
      have distinct' := P.distinct.symm
      fin_cases i <;> fin_cases j <;> simp_all [pick]
  let pair (z : Role×Role) := (site z.1,site z.2)
  let V : Fin (size r) ↪ Fin 28 := ⟨site ∘ slot r,injective.comp (finite r).1⟩
  have asSet : Finset.univ.image (fun i => (V i,V (finRotate (size r) i)))=boundary h15 a r P.p P.s := by
    change Finset.univ.image (pair ∘ sidesOf r)=_
    rw [←Finset.image_image,(finite r).2.2.2,Finset.image_union,Finset.image_image]
    have compose : pair ∘ edgeRole = rim h15 a := rfl
    rw [compose]
    by_cases low : r.val < 3 <;> simp [boundary,back,endRole,pair,site,pick,o,low]
  have adj (i : Fin (size r)) : VoronoiAdjacent d (V i) (V (finRotate (size r) i)) := by
    have hmem : (V i,V (finRotate (size r) i))∈boundary h15 a r P.p P.s := by
      rw [←asSet]; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rcases Finset.mem_union.mp hmem with mid|cut
    · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp mid
      have h := (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent C) (by omega) ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map j)
      have step : VoronoiAdjacent d (rim h15 a j).1 (rim h15 a j).2 := by
        change VoronoiAdjacent d (C.owner ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map j)) (C.owner ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map (j+1)))
        rwa [next_shift] at h
      rwa [eq] at step
    · by_cases small : r.val<3
      · have endEdge : VoronoiAdjacent d P.p (o (DiskCovering.N28.Lower.B15.CapContour.endIndex (width r))) := by simpa [small] using P.finish
        simp only [back,ite_eq_left small,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at cut
        rcases cut with eq|eq
        · rw [eq.1,eq.2]; exact endEdge.symm
        · rw [eq.1,eq.2]; exact P.left.symm
      · obtain ⟨between,endEdge⟩ := (show VoronoiAdjacent d P.p P.s ∧ VoronoiAdjacent d P.s (o (DiskCovering.N28.Lower.B15.CapContour.endIndex (width r))) by simpa [small] using P.finish)
        simp only [back,ite_eq_right small,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at cut
        rcases cut with eq|eq|eq
        · rw [eq.1,eq.2]; exact endEdge.symm
        · rw [eq.1,eq.2]; exact between.symm
        · rw [eq.1,eq.2]; exact P.left.symm
  have first : (V 0,V (finRotate (size r) 0))=(o 0,o 1) := congrArg pair (finite r).2.2.1
  have clear : (V (finRotate (size r) 0),V 0)∉allEdges (Finset.univ : Finset (VoronoiFace d)) sides := by
    have h0 : (o 0,o 1)∈boundaryEdges (Finset.univ : Finset (VoronoiFace d)) sides := by
      rw [full_boundary_eq_outer C hn (by norm_num [upperRadius,upperRadiusQ])]
      refine Finset.mem_image.mpr ⟨(DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map 0,Finset.mem_univ _,?_⟩
      rw [next_shift]; rfl
    have swapped := congrArg Prod.swap first
    change (V (finRotate (size r) 0), V 0) = (o 1, o 0) at swapped
    rw [swapped]
    exact (Finset.mem_filter.mp h0).2
  obtain ⟨F,hF⟩ := original_cycle hn V adj (finite r).2.1 clear
  have eq := hF.trans asSet
  have cap := P.count_faces hn eq
  have chi := Minimality.ThreeChain.OriginalPatch.bound F V hn hF
  have subset : vertices (boundary h15 a r P.p P.s)⊆sites F := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    rw [←eq] at he
    obtain ⟨f,hf,inc⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨_,_,hx,_,_,_,_,_⟩ := directed_edge_owners hn f inc
    exact Finset.mem_biUnion.mpr ⟨f,hf,hx⟩
  have verts : (vertices (boundary h15 a r P.p P.s)).card=size r := by
    rw [vertices,←asSet,Finset.image_image]
    change (Finset.univ.image V).card=_
    rw [Finset.card_image_of_injective _ V.injective,Finset.card_univ,Fintype.card_fin]
  refine ⟨F,eq,cap,?_⟩
  rw [Finset.card_sdiff_of_subset subset,verts]
  have numerals (r : Row) : 39-DiskCovering.N28.Lower.B15.CapPrices.outsideCount r+size r+1<2*(size r+interiorLimit r+1) := by
    fin_cases r <;> decide
  have := numerals r
  omega

end
end DiskCovering.N28.Lower.B15.CapFaces
