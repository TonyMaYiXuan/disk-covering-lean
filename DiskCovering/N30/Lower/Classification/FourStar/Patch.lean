module

public import DiskCovering.N30.Lower.Classification.FourStar.Cycle

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.FourStar
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
open DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {z : Fin D.m}

private theorem diff (i : Fin 4) : i≠i+1 := by fin_cases i <;> decide

def inner (C : Ring D z) (i : Fin 4) : D.Face:=⟨_,C.face_mem i⟩

theorem index_mem (C : Ring D z) (i j : Fin 4) : C.p j∈(inner C i).val ↔ j=i ∨ j=i+1 := by
  simp [inner,(C.neighbor j).1.symm,C.inj.eq_iff]

theorem inner_injective (C : Ring D z) : Function.Injective (inner C) := by
  intro i j h
  have fst : C.p i∈(inner C j).val:=h ▸ ((index_mem C i i).mpr (Or.inl rfl))
  have snd : C.p (i+1)∈(inner C j).val:=h ▸ ((index_mem C i _).mpr (Or.inr rfl))
  have arithmetic : ∀ i j : Fin 4,(i=j ∨ i=j+1) → (i+1=j ∨ i+1=j+1) → i=j:=by decide
  exact arithmetic i j ((index_mem C j i).mp fst) ((index_mem C j _).mp snd)

theorem full (C : Ring D z) (hi : z∉unitBoundaryCells D.center) (deg : (neighbors D.center z).card=4) :
    Finset.univ.image (inner C) = DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center z := by
  apply Finset.eq_of_subset_of_card_le
  · rintro f hf
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact (mem_star _ _).mpr (Finset.mem_insert_self _ _)
  · rw [star_card D.normalizedCover hi,deg,Finset.card_image_of_injective _ (inner_injective C)]
    decide

theorem indices_in_face (C : Ring D z) (hi : z∉unitBoundaryCells D.center) (deg : (neighbors D.center z).card=4)
    (f : D.Face) {i j : Fin 4} (a : C.p i∈f.val) (b : C.p j∈f.val) :
    i=j ∨ i=j+1 ∨ j=i+1 := by
  by_cases eq : i=j
  · exact Or.inl eq
  have adj:=face_edge D.normalizedCover f (C.inj.ne eq) a b
  obtain ⟨t,h⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
    D.prepared.private_points (C.neighbor i) adj (C.neighbor j).symm
  have hm : t ∈ Finset.univ.image (inner C) := by
    rw [full C hi deg]
    apply (mem_star _ _).mpr
    rw [h]
    exact Finset.mem_insert_self _ _
  obtain ⟨k,_,he⟩:=Finset.mem_image.mp hm
  have ax : C.p i∈(inner C k).val:=by rw [he,h]; simp
  have bx : C.p j∈(inner C k).val:=by rw [he,h]; simp
  have step : ∀ k i j : Fin 4,(i=k ∨ i=k+1) → (j=k ∨ j=k+1) → i=j ∨ i=j+1 ∨ j=i+1:=by decide
  exact step k i j ((index_mem C k i).mp ax) ((index_mem C k j).mp bx)

variable (C : Ring D z) (hz : z∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center)

include hz in
theorem corner_interior (i : Fin 4) : C.p i∉unitBoundaryCells D.center :=
  mem_interiorSites.mp (DiskCovering.Geometry.CentralPatch.CentralRootBlock.deep_neighbor_interior (Finset.mem_sdiff.mp hz).1
    (Finset.mem_sdiff.mp hz).2 (C.neighbor i))

def ClosedRim : Prop := ∀ i : Fin 4, ∃ f : D.Face, f≠inner C i ∧ C.p i∈f.val ∧ C.p (i+1)∈f.val

include hz in
theorem deep_closed : ClosedRim C := fun i =>
  interior_edge_second_face D.normalizedCover (corner_interior C hz i) (inner C i)
    ((index_mem C i i).mpr (Or.inl rfl)) ((index_mem C i _).mpr (Or.inr rfl)) (C.inj.ne (diff i))

theorem closed_of_interior (h : ∀ i,C.p i∉unitBoundaryCells D.center ∨ C.p (i+1)∉unitBoundaryCells D.center) : ClosedRim C := by
  intro i
  let a:=(index_mem C i i).mpr (Or.inl rfl)
  let b:=(index_mem C i _).mpr (Or.inr rfl)
  have ne:=C.inj.ne (diff i)
  rcases h i with hi|hi
  · exact interior_edge_second_face D.normalizedCover hi (inner C i) a b ne
  · obtain ⟨f,n,fb,fa⟩:=interior_edge_second_face D.normalizedCover hi (inner C i) b a ne.symm
    exact ⟨f,n,fa,fb⟩

variable (H : ClosedRim C)

def flank (i : Fin 4) := (H i).choose

theorem flank_spec (i : Fin 4) : flank C H i≠inner C i ∧ C.p i∈(flank C H i).val ∧ C.p (i+1)∈(flank C H i).val :=
  (H i).choose_spec

theorem flank_out_star (i : Fin 4) : z∉(flank C H i).val := by
  obtain ⟨ne,a,b⟩:=flank_spec C H i
  intro touch
  exact ne (Subtype.ext ((flank C H i).eq_three_members (C.neighbor i).1 (C.neighbor _).1 (C.inj.ne (diff i)) touch a b))

theorem flank_injective (hi : z∉unitBoundaryCells D.center) (deg : (neighbors D.center z).card=4) : Function.Injective (flank C H) := by
  intro i j he
  have ai:=(flank_spec C H i).2
  have aj:=(flank_spec C H j).2
  rw [←he] at aj
  let rel (x y : Fin 4):=x=y ∨ x=y+1 ∨ y=x+1
  have key : ∀ i j : Fin 4,rel i j → rel i (j+1) → rel (i+1) j → rel (i+1) (j+1) → i=j:=by decide
  apply key
  all_goals apply indices_in_face C hi deg (flank C H i) <;> first | exact ai.1 | exact ai.2 | exact aj.1 | exact aj.2

include hz in
theorem flank_outside (i : Fin 4) : flank C (deep_closed C hz) i∈outside D := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  rintro hf
  obtain ⟨j,_,e⟩:=Finset.mem_image.mp hf
  obtain ⟨t,tj,a,b,ab,bt,at',_⟩:=directed_edge_owners D.normalizedCover (face D j) (directed D j)
  have ht:=(face D j).eq_three_members ab at' bt a b tj
  have restrict (k : Fin 4) (m : C.p k∈(flank C (deep_closed C hz) i).val) : C.p k=t := by
    rw [←e,ht,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at m
    exact (m.resolve_left (fun h=>corner_interior C hz k (h.symm ▸ D.boundary.owner_boundary j))).resolve_left
      (fun h=>corner_interior C hz k (h.symm ▸ D.boundary.owner_boundary _))
  have H:=(flank_spec C (deep_closed C hz) i).2
  exact diff i (C.inj ((restrict _ H.1).trans (restrict _ H.2).symm))

end
end DiskCovering.N30.Lower.Classification.FourStar
