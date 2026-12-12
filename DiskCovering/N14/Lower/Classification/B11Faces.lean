module

public import DiskCovering.N14.Lower.Classification.SmallCore
public import DiskCovering.N14.Lower.Classification.BoundaryEars
public import DiskCovering.N14.Lower.Classification.OuterRing

@[expose] public section

/-! The actual B11 inner face and its three guarded BII faces. Each inner
pair has exactly these two real incident faces. Thus there is at most one
BII face at any boundary owner, before any ears are removed. -/
namespace DiskCovering.N14.Lower.Classification.B11Faces
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N14.Lower.Classification.SmallCore
noncomputable section
variable {ρ : ℝ} {D : ActualBoundaryData ρ}
variable (K : TriangleCore D)

def next (i : Fin 3) : Fin 3 := DiskCovering.N14.Lower.Classification.SmallCore.next (by decide) i

theorem next_ne (i : Fin 3) : next i≠i := by fin_cases i <;> decide

theorem labels_all_inner (hB : D.boundaryCount=11)
    {x : Fin D.prepared.m} (hx : x∉D.prepared.toPreparedCover.boundaryOwners) :
    ∃ j : Fin 3, K.label j=x := by
  classical
  let I := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.prepared.center
  let S := Finset.univ.image K.label
  have hsub : S⊆I := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (K.inner j)
  have hS : S.card=3 := by
    rw [Finset.card_image_of_injective _ K.injective]
    simp
  have hsplit := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card D.prepared.center
  have hbound := D.boundaryCount_eq_actual_owners
  change D.boundaryCount=(unitBoundaryCells D.prepared.center).card at hbound
  change (unitBoundaryCells D.prepared.center).card+I.card=D.prepared.m at hsplit
  have hbudget := D.prepared.within_budget
  have hI : I.card≤S.card := by omega
  have heq : S=I := Finset.eq_of_subset_of_card_le hsub hI
  have hxS : x∈S := by rw [heq]; exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr hx
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hxS
  exact ⟨j,hj⟩

def innerFace (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11) :
    D.prepared.toPreparedCover.Face := Classical.choose (D.inner_face_eleven hρ hB)

theorem innerFace_inner (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11) :
    D.IsInnerFace (innerFace hρ hB) :=
  (Classical.choose_spec (D.inner_face_eleven hρ hB)).1

theorem innerFace_full (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (x : Fin D.prepared.m) :
    x∉D.prepared.toPreparedCover.boundaryOwners ↔ x∈(innerFace hρ hB).val :=
  (Classical.choose_spec (D.inner_face_eleven hρ hB)).2.1 x

theorem innerFace_val (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11) :
    (innerFace hρ hB).val={K.label 0,K.label 1,K.label 2} := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨j,rfl⟩ := labels_all_inner K hB ((innerFace_full hρ hB x).mpr hx)
    fin_cases j <;> simp
  · intro hx
    apply (innerFace_full hρ hB x).mp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact K.inner _

theorem innerFace_unique (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (f : D.prepared.toPreparedCover.Face) (hf : D.IsInnerFace f) :
    f=innerFace hρ hB := by
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact (innerFace_full hρ hB x).mp (hf x hx)
  · rw [f.card,(innerFace hρ hB).card]

def guardFace (i : Fin 3) : D.prepared.toPreparedCover.Face := (K.edge i).face

theorem guards_injective (hρ : ρ<radiusMajorant) :
    Function.Injective (fun i => (K.edge i).guard) :=
  DiskCovering.N14.Lower.Classification.CycleGuards.triangle_guards_injective hρ K.label K.edge K.edge_left K.edge_right
    (SmallCore.TriangleCore.radial D K)

theorem guardFace_val (i : Fin 3) :
    (guardFace K i).val={K.label i,K.label (next i),D.cycle.owner (K.edge i).guard} := by
  have hi : K.label i∈(guardFace K i).val := by
    simpa only [guardFace,← K.edge_left i] using (K.edge i).left_mem
  have hj : K.label (next i)∈(guardFace K i).val := by
    simpa only [guardFace,next,← K.edge_right i] using (K.edge i).right_mem
  have hgi : K.label i≠D.cycle.owner (K.edge i).guard := by
    intro he
    exact K.inner i (he.symm ▸ D.cycle.owner_boundary _)
  have hgj : K.label (next i)≠D.cycle.owner (K.edge i).guard := by
    intro he
    exact K.inner (next i) (he.symm ▸ D.cycle.owner_boundary _)
  exact (guardFace K i).eq_three_members (K.injective.ne (next_ne i).symm)
    hgi hgj hi hj (K.edge i).guard_mem

theorem guardFace_outer_members (i : Fin 3) (j : Fin D.boundaryCount) :
    D.cycle.owner j∈(guardFace K i).val ↔ j=(K.edge i).guard := by
  rw [guardFace_val]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (h|h|h)
    · exact (K.inner i (h ▸ D.cycle.owner_boundary j)).elim
    · exact (K.inner (next i) (h ▸ D.cycle.owner_boundary j)).elim
    · exact D.cycle.owner_injective h
  · intro h
    exact Or.inr (Or.inr (congrArg D.cycle.owner h))

theorem guardFace_inner_members (i : Fin 3) {x : Fin D.prepared.m}
    (hx : x∉D.prepared.toPreparedCover.boundaryOwners) :
    x∈(guardFace K i).val ↔ x=K.label i ∨ x=K.label (next i) := by
  rw [guardFace_val]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (h|h|h)
    · exact Or.inl h
    · exact Or.inr h
    · exact (hx (h.symm ▸ D.cycle.owner_boundary _)).elim
  · exact fun h => h.elim Or.inl (Or.inr∘Or.inl)

theorem guardFace_not_inner (i : Fin 3) : ¬D.IsInnerFace (guardFace K i) := by
  intro hf
  exact hf _ (K.edge i).guard_mem (D.cycle.owner_boundary _)

theorem guardFace_injective (hρ : ρ<radiusMajorant) : Function.Injective (guardFace K) := by
  intro i j hij
  apply guards_injective K hρ
  apply (guardFace_outer_members K j (K.edge i).guard).1
  rw [← hij]
  exact (K.edge i).guard_mem

theorem inner_pair_faces (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin 3) (f : D.prepared.toPreparedCover.Face)
    (hi : K.label i∈f.val) (hj : K.label (next i)∈f.val) :
    f=innerFace hρ hB ∨ f=guardFace K i := by
  have hfg : innerFace hρ hB≠guardFace K i := by
    intro he
    exact guardFace_not_inner K i (he ▸ innerFace_inner hρ hB)
  apply DiskCovering.N14.Lower.Geometry.BoundaryPairFaces.all_faces_of_two D.prepared.toPreparedCover
    (K.injective.ne (next_ne i).symm) (innerFace hρ hB) (guardFace K i) hfg
  · exact (innerFace_full hρ hB _).mp (K.inner i)
  · exact (innerFace_full hρ hB _).mp (K.inner (next i))
  · rw [guardFace_val]; simp
  · rw [guardFace_val]; simp
  · exact hi
  · exact hj

theorem two_inner_members (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (f : D.prepared.toPreparedCover.Face) {x y : Fin D.prepared.m}
    (hx : x∉D.prepared.toPreparedCover.boundaryOwners)
    (hy : y∉D.prepared.toPreparedCover.boundaryOwners) (hxy : x≠y)
    (hxf : x∈f.val) (hyf : y∈f.val) :
    f=innerFace hρ hB ∨ ∃ j : Fin 3, f=guardFace K j := by
  obtain ⟨a,rfl⟩ := labels_all_inner K hB hx
  obtain ⟨b,rfl⟩ := labels_all_inner K hB hy
  have hab : a≠b := fun he => hxy (congrArg K.label he)
  have hpairs : ∀ a b : Fin 3, a≠b →
      ∃j, (a=j ∧ b=next j) ∨ (b=j ∧ a=next j) := by decide +kernel
  obtain ⟨j,hj⟩ := hpairs a b hab
  have hcases : f=innerFace hρ hB ∨ f=guardFace K j := by
    rcases hj with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact inner_pair_faces K hρ hB j f
        (by simpa only [ha] using hxf) (by simpa only [hb] using hyf)
    · exact inner_pair_faces K hρ hB j f
        (by simpa only [hb] using hyf) (by simpa only [ha] using hxf)
  exact hcases.imp id (fun h => ⟨j,h⟩)

/-- A face incident to a real BI pair is either one of the three real
BII faces, or it has exactly one inner and two actual outer labels. -/
theorem owner_inner_face_cases (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (f : D.prepared.toPreparedCover.Face)
    {x : Fin D.prepared.m} (hx : x∉D.prepared.toPreparedCover.boundaryOwners)
    (hxf : x∈f.val) (hif : D.cycle.owner i∈f.val) :
    (∃ j : Fin 3, f=guardFace K j) ∨
      ∃ j : Fin D.boundaryCount, j≠i ∧ f.val={x,D.cycle.owner i,D.cycle.owner j} := by
  have hxi : x≠D.cycle.owner i := by
    intro he
    exact hx (he.symm ▸ D.cycle.owner_boundary i)
  obtain ⟨z,hzf,hzx,hzi⟩ := face_exists_third_label f x (D.cycle.owner i)
  by_cases hz : z∈D.prepared.toPreparedCover.boundaryOwners
  · obtain ⟨j,hj⟩ := (D.cycle.owner_range z).1 hz
    have hji : j≠i := by intro he; exact hzi (hj.symm.trans (congrArg D.cycle.owner he))
    refine Or.inr ⟨j,hji,?_⟩
    exact f.eq_three_members hxi (by simpa only [hj] using hzx.symm)
      (by simpa only [hj] using hzi.symm) hxf hif (by simpa only [hj] using hzf)
  · rcases two_inner_members K hρ hB f hx hz hzx.symm hxf hzf with h | h
    · exact (innerFace_inner hρ hB _ (h ▸ hif) (D.cycle.owner_boundary i)).elim
    · exact Or.inl h

theorem guard_unique_at_owner (hρ : ρ<radiusMajorant)
    (i : Fin D.boundaryCount) {j k : Fin 3}
    (hj : D.cycle.owner i∈(guardFace K j).val)
    (hk : D.cycle.owner i∈(guardFace K k).val) : j=k := by
  apply guards_injective K hρ
  exact ((guardFace_outer_members K j i).1 hj).symm.trans
    ((guardFace_outer_members K k i).1 hk)

end
end DiskCovering.N14.Lower.Classification.B11Faces
