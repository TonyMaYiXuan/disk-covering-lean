module

public import DiskCovering.N15.Lower.Classification.Realization
public import DiskCovering.N15.Lower.Classification.DirectedBoundary
public import DiskCovering.N15.Lower.Classification.Annulus
meta import DiskCovering.N15.Lower.Classification.Realization
meta import DiskCovering.N15.Lower.Classification.DirectedBoundary
meta import DiskCovering.N15.Lower.Classification.Annulus

@[expose] public section

/-! The complete fifteen-site labeling used by the actual annulus.

The first B labels are the original outer owners in one cyclic shift.
The remaining labels are an injective enumeration of all and only the real
inner sites. Disjointness and surjectivity follow from the actual owner
range and inner-site predicate, not from cardinalities of a proposed graph.
-/
namespace DiskCovering.N15.Lower.Classification.SiteLabels

open DiskCovering.Geometry.UnitDiskVoronoi

theorem shiftIndex_eq_dihedral {B : Nat} (s b : Fin B) :
    DiskCovering.N15.Lower.Classification.Annulus.shiftIndex s b = dihedralIndex B s false b := by
  apply Fin.ext
  rfl

private theorem shift_ten : ∀ s : Fin 10,
    Function.Bijective (dihedralIndex 10 s false) := by native_decide

private theorem shift_eleven : ∀ s : Fin 11,
    Function.Bijective (dihedralIndex 11 s false) := by native_decide

theorem shift_bijective {B : Nat} (hB : B=10 ∨ B=11) (s : Fin B) :
    Function.Bijective (dihedralIndex B s false) := by
  rcases hB with rfl | rfl
  · exact shift_ten s
  · exact shift_eleven s

noncomputable section

variable {ρ : ℝ} (D : ActualBoundaryData ρ)
variable (hB : D.boundaryCount=10 ∨ D.boundaryCount=11)
variable (s : Fin D.boundaryCount)
variable (v : Fin (15-D.boundaryCount) → Fin D.prepared.m)

theorem boundary_le_fifteen (hB : D.boundaryCount=10 ∨ D.boundaryCount=11) :
    D.boundaryCount ≤ 15 := by rcases hB with h | h <;> omega

def outerSlot (i : Fin D.boundaryCount) : Fin 15 :=
  ⟨i.val,i.isLt.trans_le (boundary_le_fifteen D hB)⟩

def innerSlot (j : Fin (15-D.boundaryCount)) : Fin 15 :=
  ⟨D.boundaryCount+j.val,by
    have hbound := boundary_le_fifteen D hB
    have hj := j.isLt
    omega⟩

def siteMap (i : Fin 15) : Fin D.prepared.m :=
  if hi : i.val < D.boundaryCount then
    D.cycle.owner (dihedralIndex D.boundaryCount s false ⟨i.val,hi⟩)
  else v ⟨i.val-D.boundaryCount,by
    have hbound := boundary_le_fifteen D hB
    have hi15 := i.isLt
    omega⟩

theorem siteMap_outer (i : Fin D.boundaryCount) :
    siteMap D hB s v (outerSlot D hB i) =
      D.cycle.owner (dihedralIndex D.boundaryCount s false i) := by
  dsimp only [siteMap,outerSlot]
  rw [dite_eq_left i.isLt]

theorem siteMap_inner (j : Fin (15-D.boundaryCount)) :
    siteMap D hB s v (innerSlot D hB j) = v j := by
  have hnot : ¬D.boundaryCount+j.val < D.boundaryCount := by omega
  simp only [siteMap,innerSlot,dite_eq_right hnot,Nat.add_sub_cancel_left]

variable (hv : Function.Injective v)
variable (hrange : ∀ x : Fin D.prepared.m,D.IsInner x ↔ ∃ j,v j=x)

theorem siteMap_injective (hv : Function.Injective v)
    (hrange : ∀ x : Fin D.prepared.m,D.IsInner x ↔ ∃ j,v j=x) :
    Function.Injective (siteMap D hB s v) := by
  classical
  intro i j hij
  by_cases hi : i.val < D.boundaryCount
  · by_cases hj : j.val < D.boundaryCount
    · have ho : D.cycle.owner (dihedralIndex D.boundaryCount s false ⟨i.val,hi⟩) =
          D.cycle.owner (dihedralIndex D.boundaryCount s false ⟨j.val,hj⟩) := by
        simpa only [siteMap,dite_eq_left hi,dite_eq_left hj] using hij
      have he := (shift_bijective hB s).1 (D.cycle.owner_injective ho)
      exact Fin.ext (congrArg (fun x : Fin D.boundaryCount => x.val) he)
    · let jj : Fin (15-D.boundaryCount) := ⟨j.val-D.boundaryCount,by
        have := boundary_le_fifteen D hB
        have := j.isLt
        omega⟩
      have hjinner : D.IsInner (v jj) := (hrange _).mpr ⟨jj,rfl⟩
      have he : D.cycle.owner (dihedralIndex D.boundaryCount s false ⟨i.val,hi⟩) =
          v jj := by simpa only [siteMap,dite_eq_left hi,dite_eq_right hj,jj] using hij
      exfalso
      apply hjinner
      rw [← he]
      exact (D.cycle.owner_range _).mpr ⟨_,rfl⟩
  · by_cases hj : j.val < D.boundaryCount
    · let ii : Fin (15-D.boundaryCount) := ⟨i.val-D.boundaryCount,by
        have := boundary_le_fifteen D hB
        have := i.isLt
        omega⟩
      have hiinner : D.IsInner (v ii) := (hrange _).mpr ⟨ii,rfl⟩
      have he : v ii =
          D.cycle.owner (dihedralIndex D.boundaryCount s false ⟨j.val,hj⟩) := by
        simpa only [siteMap,dite_eq_right hi,dite_eq_left hj,ii] using hij
      exfalso
      apply hiinner
      rw [he]
      exact (D.cycle.owner_range _).mpr ⟨_,rfl⟩
    · let ii : Fin (15-D.boundaryCount) := ⟨i.val-D.boundaryCount,by
        have := boundary_le_fifteen D hB
        have := i.isLt
        omega⟩
      let jj : Fin (15-D.boundaryCount) := ⟨j.val-D.boundaryCount,by
        have := boundary_le_fifteen D hB
        have := j.isLt
        omega⟩
      have he : v ii = v jj := by
        simpa only [siteMap,dite_eq_right hi,dite_eq_right hj,ii,jj] using hij
      have hval := congrArg Fin.val (hv he)
      dsimp [ii,jj] at hval
      apply Fin.ext
      omega

theorem siteMap_surjective
    (hrange : ∀ x : Fin D.prepared.m,D.IsInner x ↔ ∃ j,v j=x) :
    Function.Surjective (siteMap D hB s v) := by
  classical
  intro x
  by_cases hx : D.IsInner x
  · obtain ⟨j,hj⟩ := (hrange x).mp hx
    exact ⟨innerSlot D hB j,(siteMap_inner D hB s v j).trans hj⟩
  · have hb : x ∈ D.prepared.toPreparedCover.boundaryOwners := by
      simpa only [DiskCovering.N15.Lower.Classification.ActualBoundaryData.IsInner,not_not] using hx
    obtain ⟨i,hi⟩ := (D.cycle.owner_range x).mp hb
    obtain ⟨j,hj⟩ := (shift_bijective hB s).2 i
    refine ⟨outerSlot D hB j,?_⟩
    rw [siteMap_outer D hB s v j,hj,hi]

def labels : Fin 15 ≃ Fin D.prepared.m :=
  Equiv.ofBijective (siteMap D hB s v)
    ⟨siteMap_injective D hB s v hv hrange,siteMap_surjective D hB s v hrange⟩

@[simp] theorem labels_apply (i : Fin 15) :
    labels D hB s v hv hrange i = siteMap D hB s v i := rfl

theorem labels_outer (i : Fin D.boundaryCount) :
    labels D hB s v hv hrange (outerSlot D hB i) =
      D.cycle.owner (dihedralIndex D.boundaryCount s false i) :=
  siteMap_outer D hB s v i

theorem labels_inner (j : Fin (15-D.boundaryCount)) :
    labels D hB s v hv hrange (innerSlot D hB j) = v j :=
  siteMap_inner D hB s v j

theorem extend_outer (i : Fin D.boundaryCount) :
    extendLabels (labels D hB s v hv hrange) i.val =
      D.cycle.owner (dihedralIndex D.boundaryCount s false i) := by
  have hi : i.val < 15 := i.isLt.trans_le (boundary_le_fifteen D hB)
  simp only [extendLabels,dite_eq_left hi]
  exact labels_outer D hB s v hv hrange i

theorem extend_outer_shift (i : Fin D.boundaryCount) :
    extendLabels (labels D hB s v hv hrange) i.val =
      D.cycle.owner (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex s i) := by
  rw [shiftIndex_eq_dihedral]
  exact extend_outer D hB s v hv hrange i

theorem extend_inner (j : Fin (15-D.boundaryCount)) :
    extendLabels (labels D hB s v hv hrange) (D.boundaryCount+j.val) = v j := by
  have hj : D.boundaryCount+j.val < 15 := (innerSlot D hB j).isLt
  simp only [extendLabels,dite_eq_left hj]
  exact labels_inner D hB s v hv hrange j

theorem labelFace_triple {m : Nat} (l : Fin 15 ≃ Fin m) (a b c : Nat) :
    labelFace l (a,b,c) = {extendLabels l a,extendLabels l b,extendLabels l c} := by
  simp only [labelFace,DiskCovering.N15.Lower.Classification.Face.vertexSet,Finset.image_insert,Finset.image_singleton]

theorem labelFace_outer_inner_inner (i : Fin D.boundaryCount)
    (j k : Fin (15-D.boundaryCount)) :
    labelFace (labels D hB s v hv hrange) (i.val,D.boundaryCount+j.val,D.boundaryCount+k.val) =
      {D.cycle.owner (dihedralIndex D.boundaryCount s false i),v j,v k} := by
  rw [labelFace_triple,extend_outer D hB s v hv hrange i,
    extend_inner D hB s v hv hrange j,extend_inner D hB s v hv hrange k]

theorem labelFace_outer_outer_inner (i j : Fin D.boundaryCount)
    (k : Fin (15-D.boundaryCount)) :
    labelFace (labels D hB s v hv hrange) (i.val,j.val,D.boundaryCount+k.val) =
      {D.cycle.owner (dihedralIndex D.boundaryCount s false i),
        D.cycle.owner (dihedralIndex D.boundaryCount s false j),v k} := by
  rw [labelFace_triple,extend_outer D hB s v hv hrange i,
    extend_outer D hB s v hv hrange j,extend_inner D hB s v hv hrange k]

theorem labelFace_outer_outer_outer (i j k : Fin D.boundaryCount) :
    labelFace (labels D hB s v hv hrange) (i.val,j.val,k.val) =
      {D.cycle.owner (dihedralIndex D.boundaryCount s false i),
        D.cycle.owner (dihedralIndex D.boundaryCount s false j),
        D.cycle.owner (dihedralIndex D.boundaryCount s false k)} := by
  rw [labelFace_triple,extend_outer D hB s v hv hrange i,
    extend_outer D hB s v hv hrange j,extend_outer D hB s v hv hrange k]

theorem labelFace_inner_inner_inner (i j k : Fin (15-D.boundaryCount)) :
    labelFace (labels D hB s v hv hrange)
      (D.boundaryCount+i.val,D.boundaryCount+j.val,D.boundaryCount+k.val) = {v i,v j,v k} := by
  rw [labelFace_triple,extend_inner D hB s v hv hrange i,
    extend_inner D hB s v hv hrange j,extend_inner D hB s v hv hrange k]

/-- Equality of the complete unordered source face family transports through
one common site labeling. No order of a face's three entries is assumed. -/
theorem map_faces_of_vertexSets_eq {m : Nat} (l : Fin 15 ≃ Fin m)
    {fs gs : List Face}
    (h : (fs.map DiskCovering.N15.Lower.Classification.Face.vertexSet).toFinset = (gs.map DiskCovering.N15.Lower.Classification.Face.vertexSet).toFinset) :
    (fs.map (labelFace l)).toFinset = (gs.map (labelFace l)).toFinset := by
  have hforward (xs ys : List Face)
      (he : (xs.map DiskCovering.N15.Lower.Classification.Face.vertexSet).toFinset = (ys.map DiskCovering.N15.Lower.Classification.Face.vertexSet).toFinset) :
      (xs.map (labelFace l)).toFinset ⊆ (ys.map (labelFace l)).toFinset := by
    intro t ht
    obtain ⟨f,hf,hft⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    have hm : f.vertexSet ∈ (xs.map DiskCovering.N15.Lower.Classification.Face.vertexSet).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,hf,rfl⟩)
    rw [he] at hm
    obtain ⟨g,hg,hgf⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨g,hg,?_⟩
    have hface : labelFace l g = labelFace l f :=
      congrArg (fun s : Finset Nat => s.image (extendLabels l)) hgf
    exact hface.trans hft
  exact Finset.Subset.antisymm (hforward fs gs h) (hforward gs fs h.symm)

theorem labelFace_sortFace {m : Nat} (l : Fin 15 ≃ Fin m) (f : Face) :
    labelFace l (DiskCovering.N15.Lower.Classification.Census.sortFace f) = labelFace l f := by
  unfold labelFace
  rw [DiskCovering.N15.Lower.Classification.Census.sortFace_vertices]

theorem map_sortFaces {m : Nat} (l : Fin 15 ≃ Fin m) (fs : List Face) :
    ((DiskCovering.N15.Lower.Classification.Census.sortFaces fs).map (labelFace l)).toFinset =
      (fs.map (labelFace l)).toFinset := by
  ext t
  constructor
  · intro ht
    obtain ⟨g,hg,hgt⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨f,hf,hfg⟩ := (DiskCovering.N15.Lower.Classification.Census.mem_sortFaces g fs).mp hg
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨f,hf,?_⟩
    rw [← hfg,labelFace_sortFace] at hgt
    exact hgt
  · intro ht
    obtain ⟨f,hf,hft⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨DiskCovering.N15.Lower.Classification.Census.sortFace f,(DiskCovering.N15.Lower.Classification.Census.mem_sortFaces _ fs).mpr ⟨f,hf,rfl⟩,?_⟩
    exact (labelFace_sortFace l f).trans hft

/-- The normalized model preserves exactly the union of its full III fan
and complete BII/BBI/BBB annulus face families. -/
theorem model_faces {m : Nat} (l : Fin 15 ≃ Fin m) (B : Nat) (p : DiskCovering.N15.Lower.Classification.Census.Parameters) :
    ((DiskCovering.N15.Lower.Classification.Census.model B p).faces.map (labelFace l)).toFinset =
      ((DiskCovering.N15.Lower.Classification.Census.coreFaces B).map (labelFace l)).toFinset ∪
        ((DiskCovering.N15.Lower.Classification.Census.annulusFaces B (15-B) 0 0 p).map (labelFace l)).toFinset := by
  change ((DiskCovering.N15.Lower.Classification.Census.sortFaces (DiskCovering.N15.Lower.Classification.Census.coreFaces B ++ DiskCovering.N15.Lower.Classification.Census.annulusFaces B (15-B) 0 0 p)).map
    (labelFace l)).toFinset = _
  rw [map_sortFaces]
  simp only [List.map_append,List.toFinset_append]

end
end DiskCovering.N15.Lower.Classification.SiteLabels
