module

public import DiskCovering.N30.Lower.Candidate.Angles.PhysicalExit
public import DiskCovering.Geometry.UnitDiskVoronoi.BoundaryCycleIncidence
meta import DiskCovering.N30.Lower.Candidate.Angles.PhysicalExit
meta import DiskCovering.Geometry.UnitDiskVoronoi.BoundaryCycleIncidence

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Angles
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N30.Lower.Candidate.Stress Force.Stress DiskCovering.N30.Lower.Candidate.Bernstein Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open scoped BigOperators Matrix

def siteOf (a : Nat) : Fin 30 := ⟨a%30,Nat.mod_lt _ (by decide)⟩
def faceSet (j : Fin 60) : Finset (Fin 30) :=
  let f := allowedFaces.getD j.val (30,30,30)
  {siteOf f.1,siteOf f.2.1,siteOf f.2.2}
def edgeSet (j : Fin 80) : Finset (Fin 30) :=
  let e := allowedEdges.getD j.val (30,30)
  {siteOf e.1,siteOf e.2}
def rimSet (j : Anchor) : Finset (Fin 30) := {boundarySite j,boundarySite (j+1)}

local instance (v : Fin 30) (f : Face) : Decidable (inFace v f) := by
  unfold inFace
  infer_instance

private def boundaryCheck (i : Fin 80) (j : Fin 60) : Bool :=
  decide (boundaryMatrix i j = if edgeSet i ⊆ faceSet j then 1 else 0)

private theorem boundaryCheck_ok : ∀ (i : Fin 80) (j : Fin 60), boundaryCheck i j = true := by
  native_decide

theorem face_set_checks :
    (∀ (i : Fin 80) (j : Fin 60), boundaryMatrix i j = if edgeSet i ⊆ faceSet j then 1 else 0) ∧
    (∀ (j k : Fin 60), faceSet j=faceSet k → j=k) ∧
    (∀ i : Fin 80, (edgeSet i).card=2) ∧
    (∀ i : Fin 80, ownerCycle i = if ∃ j : Anchor, edgeSet i=rimSet j then 1 else 0) ∧
    (∀ a b c : Fin 30, a≠b → a≠c → b≠c → allowed a.val b.val → allowed a.val c.val →
      allowed b.val c.val → ∃ j : Fin 60, faceSet j={a,b,c}) ∧
    (∀ (v : Fin 30) (j : Fin 60), inFace v (allowedFaces.getD j.val (30,30,30)) ↔ v ∈ faceSet j) := by
  refine ⟨fun i j => of_decide_eq_true (boundaryCheck_ok i j), ?_⟩
  native_decide

noncomputable section

variable {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable (E : Site ≃ Fin D.m)

def physicalFaces (j : Fin 60) := (faceSet j).map E.toEmbedding
def physicalEdge (j : Fin 80) := (edgeSet j).map E.toEmbedding

def actualChain : FaceChain := by
  classical
  exact fun j => if physicalFaces D E j ∈ voronoiFaces D.center then 1 else 0

def PhysicalEdges : Prop :=
  ∀ a b : Site, a≠b → {E a,E b} ∈ voronoiEdges D.center → allowed a.val b.val

theorem allowed_of_separation (h : ∀ a b : Site, a≠b → allowed a.val b.val=false →
    4*D.rho^2<sqDist (D.center (E a)) (D.center (E b))) : PhysicalEdges D E := by
  intro a b hab hedge
  by_contra ho
  have hh := (mem_voronoiEdges_iff _ _).mp hedge
  obtain ⟨q,hq⟩ := hh.2
  have ha := cell_distance_le D.covering (hq (E a) (by simp))
  have hb := cell_distance_le D.covering (hq (E b) (by simp))
  have hd := h a b hab (Bool.eq_false_iff.mpr ho)
  let A := D.center (E a)
  let B := D.center (E b)
  change sqDist q A ≤ _ at ha
  change sqDist q B ≤ _ at hb
  change _ < sqDist A B at hd
  dsimp [sqDist] at ha hb hd
  nlinarith [sq_nonneg (2*q.1-A.1-B.1),sq_nonneg (2*q.2-A.2-B.2)]

theorem face_in_table (h : PhysicalEdges D E) (f : Finset (Fin D.m)) (hf : f ∈ voronoiFaces D.center) :
    ∃ j : Fin 60, physicalFaces D E j=f := by
  classical
  obtain ⟨hc,w,hw⟩ := (mem_voronoiFaces_iff _ _).mp hf
  obtain ⟨a,b,c,hab,hac,hbc,hf⟩ := Finset.card_eq_three.mp hc
  subst f
  let a' := E.symm a
  let b' := E.symm b
  let c' := E.symm c
  have hh {i j : Fin D.m} (hi : i ∈ ({a,b,c} : Finset _)) (hj : j ∈ ({a,b,c} : Finset _)) (hne : i≠j) :
      allowed (E.symm i).val (E.symm j).val := by
    apply h _ _ (E.symm.injective.ne hne)
    simp only [Equiv.apply_symm_apply]
    apply (mem_voronoiEdges_iff _ _).mpr
    refine ⟨by simp [hne],w,?_⟩
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hw _ hi
    · exact hw _ hj
  obtain ⟨j,hj⟩ := face_set_checks.2.2.2.2.1 a' b' c' (E.symm.injective.ne hab) (E.symm.injective.ne hac)
    (E.symm.injective.ne hbc) (hh (by simp) (by simp) hab) (hh (by simp) (by simp) hac) (hh (by simp) (by simp) hbc)
  exact ⟨j,by simp [physicalFaces,hj,a',b',c']⟩

theorem chain_support (j : Fin 60) (hj : actualChain D E j=1) :
    Cech (fun i => D.center (E i)) D.rho (allowedFaces.getD j.val (30,30,30)) := by
  classical
  have he : physicalFaces D E j ∈ voronoiFaces D.center := by
    by_contra hn
    simp [actualChain,hn] at hj
  obtain ⟨p,hp⟩ := ((mem_voronoiFaces_iff _ _).mp he).2
  refine ⟨p,?_⟩
  intro v hv
  have hm : E v ∈ physicalFaces D E j := by
    exact Finset.mem_map.mpr ⟨v,(face_set_checks.2.2.2.2.2 v j).mp hv,rfl⟩
  have hd := cell_distance_le D.covering (hp _ hm)
  rw [show sqDist (D.center (E v)) p=sqDist p (D.center (E v)) by dsimp [sqDist]; ring]
  exact hd

def boundaryIndex (hB : D.B=16) (j : Anchor) : Fin D.B := j.cast hB.symm

theorem next_index (hB : D.B=16) (j : Anchor) :
    D.boundary.next (boundaryIndex D hB j)=boundaryIndex D hB (j+1) := by
  apply Fin.ext
  change (j.val+1)%D.B = (j+1).val
  rw [hB]
  rfl

def OwnerOrder (hB : D.B=16) : Prop := ∀ j, E (boundarySite j)=D.boundary.owner (boundaryIndex D hB j)

theorem boundary_match (hB : D.B=16) (ho : OwnerOrder D E hB) (i : Fin 80) :
    physicalEdge D E i ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary) ↔ ∃ j : Anchor, edgeSet i=rimSet j := by
  classical
  have he (j : Anchor) : (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge D.boundary) (boundaryIndex D hB j) = (rimSet j).map E.toEmbedding := by
    simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,rimSet,next_index,← ho j,← ho (j+1)]
  constructor
  · intro h
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h
    let j : Anchor := k.cast hB
    have hkj : k=boundaryIndex D hB j := Fin.ext rfl
    rw [hkj,he] at hk
    exact ⟨j,Finset.map_injective _ hk.symm⟩
  · rintro ⟨j,hj⟩
    exact Finset.mem_image.mpr ⟨boundaryIndex D hB j,Finset.mem_univ _,by simp [he,physicalEdge,hj]⟩

theorem actual_boundary_on_cycle (hB : D.B=16)
    (cycle : ∀ i : Fin 80,physicalEdge D E i∈(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary) ↔ ∃ j : Anchor,edgeSet i=rimSet j)
    (h : PhysicalEdges D E) :
    boundaryMatrix *ᵥ actualChain D E = ownerCycle := by
  classical
  funext i
  let edge := physicalEdge D E i
  let S := (voronoiFaces D.center).filter (fun f => edge⊆f)
  let ids := Finset.univ.filter (fun j : Fin 60 => edgeSet i ⊆ faceSet j ∧ physicalFaces D E j ∈ voronoiFaces D.center)
  have fm (j : Fin 60) : edge ⊆ physicalFaces D E j ↔ edgeSet i ⊆ faceSet j := Finset.map_subset_map
  have im : ids.image (physicalFaces D E)=S := by
    ext f
    constructor
    · intro hh
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hh
      have hmem := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨hmem.2,(fm j).mpr hmem.1⟩
    · intro hh
      obtain ⟨hf,hs⟩ := Finset.mem_filter.mp hh
      obtain ⟨j,rfl⟩ := face_in_table D E h f hf
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fm j).mp hs,hf⟩,rfl⟩
  have finj : Function.Injective (physicalFaces D E) := fun j k he =>
    face_set_checks.2.1 j k (Finset.map_injective _ he)
  have hcard : ids.card=S.card := by rw [← im,Finset.card_image_of_injective _ finj]
  have hb : (boundaryMatrix *ᵥ actualChain D E) i=(S.card : F₂) := by
    rw [← hcard]
    change (∑ j, boundaryMatrix i j*actualChain D E j)=(ids.card : F₂)
    rw [show ids.card=∑ j : Fin 60, if edgeSet i ⊆ faceSet j ∧ physicalFaces D E j ∈ voronoiFaces D.center then 1 else 0
      from Finset.card_filter _ _, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [face_set_checks.1,actualChain]
    split_ifs <;> simp_all
  rw [hb,face_set_checks.2.2.2.1]
  simp only [← cycle i]
  by_cases hedge : edge ∈ voronoiEdges D.center
  · have hc := (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.face_incidence D.boundary) D.normalizedCover D.rho_half edge hedge
    change S.card=_ at hc
    rw [hc]
    change (↑(if edge ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary) then 1 else 2 : Nat) : F₂)=(if edge ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary) then 1 else 0)
    by_cases he : edge ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary)
    · simp [he]
    · simp [he]
      decide +kernel
  · have hnb : edge ∉ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary) := fun he =>
      hedge ((Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges_subset D.boundary) (by change 2≤D.B; omega) he)
    have hS : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨hh,he⟩ := Finset.mem_filter.mp hf
      obtain ⟨w,hw⟩ := ((mem_voronoiFaces_iff _ _).mp hh).2
      exact hedge ((mem_voronoiEdges_iff _ _).mpr ⟨by simpa only [edge,physicalEdge,Finset.card_map] using face_set_checks.2.2.1 i,
        w,fun v hv => hw v (he hv)⟩)
    simp [hS,show physicalEdge D E i ∉ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary) from hnb]

theorem actual_boundary (hB : D.B=16) (ho : OwnerOrder D E hB) (h : PhysicalEdges D E) :
    boundaryMatrix *ᵥ actualChain D E = ownerCycle :=
  actual_boundary_on_cycle D E hB (boundary_match D E hB ho) h

end
end DiskCovering.N30.Lower.Candidate.Angles
