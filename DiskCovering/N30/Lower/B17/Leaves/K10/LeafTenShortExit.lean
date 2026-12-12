module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenShortMesh

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenShortExit
open Root (upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskNames DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskRows K9.LeafNineWords K9.LeafNineTariff K9.LeafNineMount DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchMesh DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPlacement DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchSets K9.LeafNineWalk
open DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenRestoredData DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDeepNames DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenShortMesh DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.EighteenFan.Dominant.Triangle
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} {A : Leaf M p x} (Q : Installation M P A)
variable (Z : Deeps M)

/-- Mount the twelve original core triangles and the selected original exterior cells
on the same reflected coordinate system. The unused faces keep their full area allowance. -/
theorem excluded (disk : DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.Disk (active Q Z))
    (pay : ∀(i : Fin 17) (s : Source),s∈DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenSources.permitted i.val→Mount s→False) (hm : M.diagram.m=30) (hu : M.diagram.rho<upperRadius) (charged : K9.LeafNinePatterns.taxed Q.pattern=true) : False:=by
  obtain ⟨j,F,Z',member,real⟩:=mesh Q Z disk charged
  let s:=DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords.restored (tail j) F (markSlots Q.picks)
  let ns:=number Q Z'
  have data:=bounds member
  obtain ⟨first,last,unique,limits⟩:=data
  let entry (i : Fin s.faces.length) := Classical.choice (real (s.faces.get i) (s.faces.get_mem i))
  let chosen (i : ℕ) : M.diagram.Face := if h:i<s.faces.length then (entry ⟨i,h⟩).F else P.outsideFace Q.i
  have one (i : Fin s.faces.length) : chosen i.val=(entry i).F:=by simp [chosen,i.isLt]
  have faceSet (i : Fin s.faces.length) : (chosen i.val).val=(vertices id (s.faces.get i)).image ns:=by
    rw [one];simpa only [vertices,id_eq,Finset.image_insert,Finset.image_singleton] using (entry i).labels
  have exteriorRange (i : Fin s.faces.length) (v : ℕ) (h : v∈vertices id (s.faces.get i)) : v∈Set.Ico 17 47:=by
    apply limits _ (s.faces.get_mem i) v
    simpa only [slots,vertices,id_eq,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using h
  have noRepeat : Function.Injective (fun i : Fin s.faces.length=>chosen i.val):=by
    intro i j' eq
    have original : (vertices id (s.faces.get i)).image ns=(vertices id (s.faces.get j')).image ns:=
      (faceSet i).symm.trans ((congrArg Subtype.val eq).trans (faceSet j'))
    have sub (i j' : Fin s.faces.length) (h : (vertices id (s.faces.get i)).image ns=(vertices id (s.faces.get j')).image ns) :
        vertices id (s.faces.get i)⊆vertices id (s.faces.get j'):=by
      intro n nm
      obtain ⟨v,vm,e⟩:=Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem ns nm)
      exact (DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDeepNames.injective Q Z' (exteriorRange j' v vm) (exteriorRange i n nm) e) ▸ vm
    have equal:=Finset.Subset.antisymm (sub i j' original) (sub j' i original.symm)
    apply Fin.ext
    apply (unique.getElem_inj_iff (i:=i.val) (j:=j'.val) (hi:=by rw [List.length_map]; exact i.isLt) (hj:=by rw [List.length_map]; exact j'.isLt)).mp
    simpa only [List.getElem_map,List.get_eq_getElem] using equal
  have address {t : Triangle} {i : ℕ} (h : (t,i)∈s.faces.zipIdx) :
      ∃j : Fin s.faces.length,j.val=i ∧ s.faces.get j=t:=by
    let j : Fin s.faces.length:=⟨i,(List.mem_zipIdx' h).1⟩
    refine ⟨j,rfl,?_⟩
    have e:=List.mk_mem_zipIdx_iff_getElem?.mp h
    rw [List.getElem?_eq_getElem j.isLt] at e
    exact Option.some.inj e
  let C : Chart D A.boundary s:=
    ⟨DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchMesh.base M Q.roles A.boundary Q.k Q.back,Q.back,by rw [first];decide,by rw [first];exact last,
      ns,switches Q Z',chosen,by
        intro t i atI v used
        obtain ⟨j,rfl,rfl⟩:=address atI
        have range:=limits _ (s.faces.get_mem j) v used
        have present : v∈vertices id (s.faces.get j):=by
          simpa only [vertices,id_eq,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using used
        exact ⟨range.1,first.symm ▸ range.2,(faceSet j).symm ▸ Finset.mem_image_of_mem ns present⟩⟩
  apply pay j s member
  apply K9.LeafNineOriented.complement D A.boundary C hm hu rfl rfl rfl noRepeat
  intro t i atI
  obtain ⟨j,rfl,rfl⟩:=address atI
  change (if Q.back then (ns _,ns _) else (ns _,ns _))∈directedEdges (positiveTriangle (chosen j.val)) ∧ _ ∧ _
  rw [one j]
  exact ⟨(entry j).directed,K9.LeafNinePatchSets.Installation.distinctThird (entry j).labels⟩

end
end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenShortExit
