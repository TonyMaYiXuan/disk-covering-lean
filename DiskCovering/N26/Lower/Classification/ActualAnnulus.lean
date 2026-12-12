module

public import DiskCovering.N26.Lower.Classification.ActualRim
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
public import DiskCovering.Geometry.Radial.BoundaryFaceCount
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace DiskCovering.N26.Lower.Classification.ActualCentral
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def Frame.middleFace (i : Fin A.rim.size) (j : Fin (A.advance i)) : VoronoiFace d :=
  (A.star i).face ⟨j.val+1,by have hj := j.isLt; unfold Frame.advance at hj; omega⟩

private theorem shell_not_owner (i : Fin A.rim.size) : A.rim.vertex i ∉ unitBoundaryCells d :=
  mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)

theorem Frame.star_three (i : Fin A.rim.size) : 3 ≤ (A.star i).length := by
  let P := A.star i
  have htwo := P.length_ge_two
  by_contra h
  have hlen : P.length = 2 := by change ¬ 3 ≤ P.length at h; omega
  let k : Fin (P.length-1) := ⟨0,by omega⟩
  have hf := P.face_allowed k
  apply hf
  rw [P.face_vertices k]
  have hk : P.vertex ⟨k.val+1,by have := k.isLt; omega⟩ =
      A.rim.vertex (finRotate A.rim.size i) := by
    apply Eq.trans _ P.last_eq
    apply congrArg P.vertex
    apply Fin.ext
    dsimp [k]; omega
  rw [hk,show P.vertex ⟨k.val,by have := k.isLt; omega⟩ =
    A.rim.vertex (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i) from P.first_eq]
  simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using
    And.intro (Finset.mem_inter.mp (A.rim.vertex_mem i)).1
    ⟨(Finset.mem_inter.mp (A.rim.vertex_mem _)).1,(Finset.mem_inter.mp (A.rim.vertex_mem _)).1⟩

theorem firstFace (i : Fin A.rim.size) (k : Fin ((A.star i).length-1))
    (hk : k.val = 0) :
    (A.star i).face k = A.rim.outsideFace (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i) := by
  let P := A.star i
  have h := P.face_direction k
  have hkl : k.val < P.length-1 := k.isLt
  have h0 : (⟨k.val,by omega⟩ : Fin P.length) =
      ⟨0,by have := P.length_ge_two; omega⟩ := Fin.ext hk
  rw [h0,P.first_eq] at h
  apply directed_edge_unique A.diagram.normalized _ _ _ h
  have he := A.rim.outside_edge (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)
  rw [Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous A.rim i] at he
  exact he

theorem lastFace (i : Fin A.rim.size) (k : Fin ((A.star i).length-1))
    (hk : k.val+2 = (A.star i).length) :
    (A.star i).face k = A.rim.outsideFace i := by
  let P := A.star i
  have hkl : k.val < P.length-1 := k.isLt
  let l : Fin P.length := ⟨k.val,by omega⟩
  let r : Fin P.length := ⟨k.val+1,by omega⟩
  have hlast : P.vertex r = A.rim.vertex (finRotate A.rim.size i) := by
    apply Eq.trans _ P.last_eq
    apply congrArg P.vertex
    apply Fin.ext
    dsimp [r,P]
    omega
  have hv : P.vertex r ∈ (positiveTriangle (P.face k)).vertices := by
    rw [positiveTriangle_vertices,P.face_vertices]
    simp [r]
  have hne : P.vertex r ≠ P.vertex l := by
    apply P.vertex.injective.ne
    intro he
    have := congrArg Fin.val he
    dsimp [r,l] at this
    omega
  have he := (Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid A.diagram.normalized _)
    (P.face_direction k) hv (P.vertex_ne r) hne).2
  rw [hlast] at he
  exact directed_edge_unique A.diagram.normalized _ _ _ he (A.rim.outside_edge i)

/-- Exhaust the actual exterior faces at a saturated block. A middle face is
indexed by its actual shell slot and its position along the positive exterior path. -/
theorem Frame.exterior_cases (hQ : originalBlock A.root = interiorSites d)
    (f : VoronoiFace d) (hf : ¬ f.val ⊆ originalBlock A.root) :
    f.val ⊆ unitBoundaryCells d ∨ (∃ i, A.rim.outsideFace i = f) ∨
      ∃ i j, A.middleFace i j = f := by
  by_cases h : f.val ⊆ unitBoundaryCells d
  · exact Or.inl h
  obtain ⟨v,hv,hI⟩ := Finset.not_subset.mp h
  have hvQ : v ∈ originalBlock A.root := by
    rw [hQ]
    exact mem_interiorSites.mpr hI
  have hvS : v ∈ shellSites d := by
    by_contra hS
    exact hf (Geometry.CentralPatch.CentralPatchLink.deep_face_subset A.diagram.normalized A.root hvQ hS f hv)
  have hm : v ∈ Finset.univ.image A.rim.vertex := by
    rw [A.rim.vertex_image]; exact Finset.mem_inter.mpr ⟨hvQ,hvS⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨k,hk⟩ := (A.star i).face_complete f hf hv
  by_cases h0 : k.val = 0
  · exact Or.inr (Or.inl ⟨_,(firstFace A i k h0).symm.trans hk⟩)
  by_cases hl : k.val+2 = (A.star i).length
  · exact Or.inr (Or.inl ⟨_,(lastFace A i k hl).symm.trans hk⟩)
  let j : Fin (A.advance i) := ⟨k.val-1,by
    have := k.isLt; unfold Frame.advance; omega⟩
  refine Or.inr (Or.inr ⟨i,j,?_⟩)
  apply Eq.trans _ hk
  apply congrArg (A.star i).face
  apply Fin.ext
  change k.val-1+1 = k.val
  omega

theorem Frame.middle_one_shell (hQ : originalBlock A.root = interiorSites d)
    (i : Fin A.rim.size) (j : Fin (A.advance i)) :
    (A.middleFace i j).val ∩ interiorSites d = {A.rim.vertex i} := by
  obtain ⟨a,b,_,h⟩ := A.advance_faces hQ i j
  change (A.middleFace i j).val = _ at h
  rw [h]
  ext v
  have hv := mem_interiorSites.mpr (shell_not_owner A i)
  have ha : C.owner a ∉ interiorSites d := fun hm => mem_interiorSites.mp hm (C.owner_boundary a)
  have hb : C.owner b ∉ interiorSites d := fun hm => mem_interiorSites.mp hm (C.owner_boundary b)
  simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨h|h|h,hm⟩
    · exact h
    · exact (ha (h ▸ hm)).elim
    · exact (hb (h ▸ hm)).elim
  · rintro rfl; exact ⟨Or.inl rfl,hv⟩

theorem Frame.outer_two_shell (i : Fin A.rim.size) :
    (A.rim.outsideFace i).val ∩ interiorSites d =
      {A.rim.vertex i,A.rim.vertex (finRotate A.rim.size i)} := by
  rw [A.rim.outside_vertices]
  ext v
  have h0 := mem_interiorSites.mpr (shell_not_owner A i)
  have h1 := mem_interiorSites.mpr (shell_not_owner A (finRotate A.rim.size i))
  have ho : A.rim.support i ∉ interiorSites d := fun hm =>
    mem_interiorSites.mp hm (A.rim.support_outer i)
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h|h|h,hm⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact (ho (h ▸ hm)).elim
  · rintro (rfl|rfl)
    · exact ⟨Or.inl rfl,h0⟩
    · exact ⟨Or.inr (Or.inl rfl),h1⟩

theorem Frame.middle_injective (hQ : originalBlock A.root = interiorSites d) :
    Function.Injective (fun p : Σ i : Fin A.rim.size, Fin (A.advance i) =>
      A.middleFace p.1 p.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  have h := congrArg (fun f : VoronoiFace d => f.val ∩ interiorSites d) he
  change (A.middleFace i j).val ∩ _ = (A.middleFace k l).val ∩ _ at h
  rw [A.middle_one_shell hQ,A.middle_one_shell hQ] at h
  have hik := A.rim.vertex.injective (Finset.singleton_injective h)
  subst k
  have hh := (A.star i).face.injective he
  have hv := congrArg Fin.val hh
  have hjl : j=l := Fin.ext (by change j.val+1=l.val+1 at hv; omega)
  subst l
  rfl

theorem Frame.rimFace_injective : Function.Injective A.rim.outsideFace := by
  intro i j he
  have h := congrArg (fun f : VoronoiFace d => f.val ∩ interiorSites d) he
  change (A.rim.outsideFace i).val ∩ _ = (A.rim.outsideFace j).val ∩ _ at h
  rw [A.outer_two_shell,A.outer_two_shell] at h
  have hsubset {a b c e : Fin n} (hp : ({a,b}:Finset (Fin n)) = {c,e}) : a=c ∨ a=e := by
    have ha : a ∈ ({c,e}:Finset (Fin n)) := hp ▸ Finset.mem_insert_self a {b}
    simpa using ha
  rcases hsubset h with h₁|h₁
  · exact A.rim.vertex.injective h₁
  rcases hsubset h.symm with h₂|h₂
  · exact (A.rim.vertex.injective h₂).symm
  · have hi := A.rim.vertex.injective h₁
    have hj := A.rim.vertex.injective h₂
    exact False.elim (Geometry.FiniteComplex.FiniteCyclicList.rotate_twice_ne A.rim.size_ge_three i (by
      calc
        finRotate A.rim.size (finRotate A.rim.size i) = finRotate A.rim.size j := by rw [← hj]
        _ = i := hi.symm))

abbrev OwnerFace (d : Fin n → Point) := {f : VoronoiFace d // f.val ⊆ unitBoundaryCells d}

private abbrev Roles := Geometry.CentralPatch.CentralPatchEuler.PatchFace d (originalBlock A.root) ⊕
  (OwnerFace d ⊕ (Fin A.rim.size ⊕ (Σ i : Fin A.rim.size, Fin (A.advance i))))

private def realize : Roles A → VoronoiFace d
  | .inl f => f.val
  | .inr (.inl f) => f.val
  | .inr (.inr (.inl i)) => A.rim.outsideFace i
  | .inr (.inr (.inr p)) => A.middleFace p.1 p.2

private def grade (f : VoronoiFace d) := (f.val ∩ interiorSites d).card

private theorem grade_patch (f : Geometry.CentralPatch.CentralPatchEuler.PatchFace d (originalBlock A.root)) :
    grade (realize A (.inl f)) = 3 := by
  change (f.val.val ∩ interiorSites d).card = 3
  rw [Finset.inter_eq_left.mpr (f.property.trans (originalBlock_subset A.root)),f.val.card]

private theorem grade_owner (f : OwnerFace d) : grade (realize A (.inr (.inl f))) = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hm := Finset.mem_inter.mp hx
  exact (mem_interiorSites.mp hm.2) (f.property hm.1)

private theorem grade_rim (i : Fin A.rim.size) :
    grade (realize A (.inr (.inr (.inl i)))) = 2 := by
  change ((A.rim.outsideFace i).val ∩ interiorSites d).card = 2
  rw [A.outer_two_shell,Finset.card_pair (A.rim.consecutive_ne A.diagram.normalized i)]

private theorem grade_middle (hQ : originalBlock A.root = interiorSites d)
    (p : Σ i : Fin A.rim.size, Fin (A.advance i)) :
    grade (realize A (.inr (.inr (.inr p)))) = 1 := by
  change ((A.middleFace p.1 p.2).val ∩ interiorSites d).card = 1
  rw [A.middle_one_shell hQ,Finset.card_singleton]

private theorem realize_bijective (hQ : originalBlock A.root = interiorSites d) :
    Function.Bijective (realize A) := by
  constructor
  · rintro (a|a|a|a) (b|b|b|b) he
    all_goals have hr := congrArg grade he
    all_goals simp only [grade_patch,grade_owner,grade_rim,grade_middle A hQ] at hr
    all_goals try omega
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact congrArg (fun x => Sum.inr (Sum.inl x)) (Subtype.ext he)
    · exact congrArg (fun x => Sum.inr (Sum.inr (Sum.inl x))) (A.rimFace_injective he)
    · exact congrArg (fun x => Sum.inr (Sum.inr (Sum.inr x))) (A.middle_injective hQ he)
  · intro f
    by_cases hf : f.val ⊆ originalBlock A.root
    · exact ⟨.inl ⟨f,hf⟩,rfl⟩
    rcases A.exterior_cases hQ f hf with ho|⟨i,hi⟩|⟨i,j,hj⟩
    · exact ⟨.inr (.inl ⟨f,ho⟩),rfl⟩
    · exact ⟨.inr (.inr (.inl i)),hi⟩
    · exact ⟨.inr (.inr (.inr ⟨i,j⟩)),hj⟩

/-- Count all shell advances and all pure-owner faces once. This uses Euler on
both true patches, so a zero-length fan and both faces at the cut are included. -/
theorem Frame.advance_sum (hQ : originalBlock A.root = interiorSites d) :
    (∑ i, A.advance i) + Fintype.card (OwnerFace d) = C.count := by
  let e := Equiv.ofBijective (realize A) (realize_bijective A hQ)
  have hr := Fintype.card_congr e
  change Fintype.card (Geometry.CentralPatch.CentralPatchEuler.PatchFace d (originalBlock A.root) ⊕
    (OwnerFace d ⊕ (Fin A.rim.size ⊕ (Σ i : Fin A.rim.size, Fin (A.advance i))))) =
    Fintype.card (VoronoiFace d) at hr
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,Geometry.CentralPatch.CentralPatchEuler.face_card,
    Fintype.card_coe] at hr
  have hall := Geometry.Radial.BoundaryFaceOrientation.face_count C A.diagram.normalized A.diagram.radius_lt_half
  have hpart := boundary_card_add_interior_card d
  rw [← C.count_eq_boundary_card,← hQ] at hpart
  have hcentral := A.faces
  rw [show Fintype.card (OwnerFace d) = (Geometry.CentralPatch.CentralPatchEuler.faceSets d (unitBoundaryCells d)).card
      from Geometry.CentralPatch.CentralPatchEuler.face_card d (unitBoundaryCells d)]
  omega

end
end DiskCovering.N26.Lower.Classification.ActualCentral
