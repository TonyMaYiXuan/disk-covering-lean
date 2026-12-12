module

public import DiskCovering.N18.Lower.Classification.Shadow
public import DiskCovering.N18.Lower.Classification.StructureArithmetic

@[expose] public section

/-! Glue from a physical supported circle to the same-origin F/J exclusion.

Every slot contains actual site labels and an actual three-site Voronoi face.
The geometric extraction of a circle whose shadows cover one turn remains a
separate obligation. In particular `covers_directions` is not asserted merely
because a cycle can be found in an abstract graph.
-/

namespace DiskCovering.N18.Lower.Classification
open Root (arcCapA)
open Geometry.Basic (sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open scoped BigOperators
open Geometry.UnitDiskVoronoi

noncomputable section

structure SupportedCircle {R : ℝ} (P : StrictInput R) (k : ℕ) where
  vertex : Fin k → Fin P.diagram.m
  injective : Function.Injective vertex
  next : Equiv.Perm (Fin k)
  next_ne : ∀ i, next i ≠ i
  connected : ∀ i j, ∃ t : ℕ, (next : Fin k → Fin k)^[t] i = j
  guard : Fin k → Fin P.boundary.count
  face : Fin k → P.Face
  first_mem : ∀ i, vertex i ∈ (face i).val
  second_mem : ∀ i, vertex (next i) ∈ (face i).val
  owner_mem : ∀ i, P.boundary.owner (guard i) ∈ (face i).val
  inner : ∀ i, vertex i ∉ P.diagram.toPreparedCover.boundaryOwners
  covers_directions : 1 ≤ ∑ i, P.edgeShadow (vertex i) (vertex (next i))

namespace SupportedCircle

variable {R : ℝ} {P : StrictInput R} {k : ℕ} (C : SupportedCircle P k)

def incident (j : Fin k) : Finset (Fin k) := {j, C.next.symm j}

theorem self_ne_previous (j : Fin k) : j ≠ C.next.symm j := by
  intro h
  have hn : C.next j = j := by
    calc
      C.next j = C.next (C.next.symm j) := congrArg C.next h
      _ = j := C.next.apply_symm_apply j
  exact C.next_ne j hn

theorem incident_card (j : Fin k) : (C.incident j).card = 2 := by
  simp [incident, C.self_ne_previous j]

theorem ordinary (i : Fin k) :
    P.arc (C.guard i) ∈ DiskCovering.N18.Lower.Classification.Capacity.domain .F ∧
      P.edgeShadow (C.vertex i) (C.vertex (C.next i)) ≤
        DiskCovering.N18.Lower.Classification.Capacity.value .F (P.arc (C.guard i)) :=
  P.ordinary_shadow_and_domain (C.guard i) (C.face i)
    (C.vertex i) (C.vertex (C.next i)) (C.owner_mem i)
    (C.first_mem i) (C.second_mem i)

/-- Both exceptional edges retain the same site `vertex j`. On the incoming
edge the actual unoriented angle is reversed, while the face is unchanged. -/
theorem origin_incident (j i : Fin k) (hi : i ∈ C.incident j)
    (ho : sqNorm (P.diagram.center (C.vertex j)) ≤ P.rho ^ 2) :
    P.arc (C.guard i) ∈ DiskCovering.N18.Lower.Classification.Capacity.domain .J ∧
      P.edgeShadow (C.vertex i) (C.vertex (C.next i)) ≤
        DiskCovering.N18.Lower.Classification.Capacity.value .J (P.arc (C.guard i)) := by
  have hcases : i = j ∨ i = C.next.symm j := by
    simpa [incident] using hi
  rcases hcases with hself | hprev
  · subst i
    exact P.origin_shadow_and_domain (C.guard j) (C.face j)
      (C.vertex j) (C.vertex (C.next j)) (C.owner_mem j)
      (C.first_mem j) (C.second_mem j) ho
  · subst i
    have hj : C.next (C.next.symm j) = j := C.next.apply_symm_apply j
    have hfirst : C.vertex j ∈ (C.face (C.next.symm j)).val := by
      simpa only [hj] using C.second_mem (C.next.symm j)
    have h := P.origin_shadow_and_domain (C.guard (C.next.symm j))
      (C.face (C.next.symm j)) (C.vertex j) (C.vertex (C.next.symm j))
      (C.owner_mem _) hfirst (C.first_mem _) ho
    refine ⟨h.1, ?_⟩
    rw [hj, P.edgeShadow_symm]
    exact h.2

theorem resource (hguard : Function.Injective C.guard) :
    1 - ((P.boundary.count : ℝ) - (k : ℝ)) * (arcCapA : ℝ) ≤
      ∑ i, P.arc (C.guard i) :=
  injective_guard_resource P.arc C.guard hguard P.arc_sum
    (fun i => (P.arc_lt_cap i).le)

end SupportedCircle

theorem six_circle_no_origin {R : ℝ} {P : StrictInput R}
    (C : SupportedCircle P 6) (hB : P.boundary.count = 11)
    (hguard : Function.Injective C.guard) (j : Fin 6) :
    P.rho ^ 2 < sqNorm (P.diagram.center (C.vertex j)) := by
  by_contra hn
  have ho : sqNorm (P.diagram.center (C.vertex j)) ≤ P.rho ^ 2 := le_of_not_gt hn
  apply Origin.actual_six_cycle_exclusion
    (fun i => P.arc (C.guard i))
    (fun i => P.edgeShadow (C.vertex i) (C.vertex (C.next i)))
    (C.incident j) (C.incident_card j)
  · simpa only [hB, Nat.cast_ofNat, show (11 : ℝ) - 6 = 5 by norm_num]
      using C.resource hguard
  · exact C.covers_directions
  · intro i _
    exact C.ordinary i
  · intro i hi
    exact C.origin_incident j i hi ho

theorem five_circle_no_origin {R : ℝ} {P : StrictInput R}
    (C : SupportedCircle P 5) (hB : P.boundary.count = 12)
    (hguard : Function.Injective C.guard) (j : Fin 5) :
    P.rho ^ 2 < sqNorm (P.diagram.center (C.vertex j)) := by
  by_contra hn
  have ho : sqNorm (P.diagram.center (C.vertex j)) ≤ P.rho ^ 2 := le_of_not_gt hn
  apply Origin.actual_five_cycle_exclusion
    (fun i => P.arc (C.guard i))
    (fun i => P.edgeShadow (C.vertex i) (C.vertex (C.next i)))
    (C.incident j) (C.incident_card j)
  · simpa only [hB, Nat.cast_ofNat, show (12 : ℝ) - 5 = 7 by norm_num]
      using C.resource hguard
  · exact C.covers_directions
  · intro i _
    exact C.ordinary i
  · intro i hi
    exact C.origin_incident j i hi ho

namespace StrictInput

variable {R : ℝ} (P : StrictInput R)

def innerSites : Finset (Fin P.diagram.m) :=
  Finset.univ \ P.diagram.toPreparedCover.boundaryOwners

theorem innerSites_count : P.boundary.count + P.innerSites.card = P.diagram.m := by
  have hb : P.boundary.count ≤ P.diagram.m := P.boundary_count_lt_actual.le
  have hc : P.diagram.toPreparedCover.boundaryOwners.card = P.boundary.count :=
    P.boundary.count_eq_boundary_card.symm
  have hi : P.innerSites.card = P.diagram.m - P.boundary.count := by
    rw [innerSites, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hc]
  omega

theorem owner_not_origin (i : Fin P.boundary.count) :
    P.rho ^ 2 < sqNorm (P.diagram.center (P.boundary.owner i)) := by
  apply DiskCovering.N18.Lower.Classification.Origin.boundary_disk_not_origin P.rho_nonneg P.rho_lt_half
    (boundaryPoint_sqNorm (P.boundary.turns i.castSucc))
  exact cell_distance_le P.diagram.cover (P.boundary.arc_endpoints i).1

theorem boundary_not_origin {i : Fin P.diagram.m}
    (hi : i ∈ P.diagram.toPreparedCover.boundaryOwners) :
    P.rho ^ 2 < sqNorm (P.diagram.center i) := by
  obtain ⟨j, rfl⟩ := (P.boundary.owner_range i).1 hi
  exact P.owner_not_origin j

/-- The exact geometric filling datum still to be constructed by the
III-only disk theorem: one ACTUAL face containing zero. Its rods are already
the physical nearest-point rods; they are not supplied independently here. -/
structure OriginFace where
  face : P.Face
  inner : ∀ i ∈ face.val, i ∈ P.innerSites
  weight : Fin P.diagram.m → ℝ
  nonnegative : ∀ i ∈ face.val, 0 ≤ weight i
  mass : ∑ i ∈ face.val, weight i = 1
  barycenter_x : ∑ i ∈ face.val, weight i * (P.diagram.center i).1 = 0
  barycenter_y : ∑ i ∈ face.val, weight i * (P.diagram.center i).2 = 0

theorem OriginFace.actual_origin_site (D : P.OriginFace) :
    ∃ i ∈ P.innerSites, sqNorm (P.diagram.center i) ≤ P.rho ^ 2 := by
  obtain ⟨i, hi, ho⟩ := DiskCovering.N18.Lower.Classification.Origin.vertex_covers_origin D.face.val P.diagram.center
    D.weight (P.facePoint D.face) P.rho D.nonnegative D.mass
    D.barycenter_x D.barycenter_y (fun i hi => P.face_rods D.face hi)
  exact ⟨i, D.inner i hi, ho⟩

theorem circle_card_le_inner {k : ℕ} (C : SupportedCircle P k) :
    k ≤ P.innerSites.card := by
  classical
  have hsubset : Finset.univ.image C.vertex ⊆ P.innerSites := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    simp [innerSites, C.inner j]
  have hcard : (Finset.univ.image C.vertex).card = k := by
    simpa using Finset.card_image_of_injective Finset.univ C.injective
  have hle := Finset.card_le_card hsubset
  rwa [hcard] at hle

/-- The circle cannot use all inner sites once its vertices have been
excluded as origin disks. This supplies the strict counting step that rules
out every m=17 branch; no additional center is inserted. -/
theorem circle_card_lt_inner {k : ℕ} (C : SupportedCircle P k) (D : P.OriginFace)
    (hcircle : ∀ j, P.rho ^ 2 < sqNorm (P.diagram.center (C.vertex j))) :
    k < P.innerSites.card := by
  classical
  have hsubset : Finset.univ.image C.vertex ⊆ P.innerSites := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    simp [innerSites, C.inner j]
  have hcard : (Finset.univ.image C.vertex).card = k := by
    simpa using Finset.card_image_of_injective Finset.univ C.injective
  obtain ⟨i, hi, ho⟩ := D.actual_origin_site
  have hn : i ∉ Finset.univ.image C.vertex := by
    intro him
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp him
    exact (not_lt_of_ge ho) (hcircle j)
  by_contra hlt
  have hreverse : P.innerSites.card ≤ (Finset.univ.image C.vertex).card := by omega
  have heq := Finset.eq_of_subset_of_card_le hsubset hreverse
  exact hn (heq.symm ▸ hi)

/-- All arithmetic after the still separate initial F/G circle reduction is
now connected to physical F/J faces and one origin-containing III face. -/
theorem actual_eighteen_of_supported_circle {k : ℕ}
    (C : SupportedCircle P k) (D : P.OriginFace)
    (hpre : (P.boundary.count = 11 ∧ 6 ≤ k) ∨
      (P.boundary.count = 12 ∧ 5 ≤ k) ∨ (P.boundary.count = 13 ∧ 5 ≤ k))
    (hguard_six : P.boundary.count = 11 → k = 6 → Function.Injective C.guard)
    (hguard_five : P.boundary.count = 12 → k = 5 → Function.Injective C.guard) :
    P.diagram.m = 18 ∧
    ((P.boundary.count = 11 ∧ P.innerSites.card = 7 ∧ k = 7) ∨
     (P.boundary.count = 11 ∧ P.innerSites.card = 7 ∧ k = 6) ∨
     (P.boundary.count = 12 ∧ P.innerSites.card = 6 ∧ k = 6) ∨
     (P.boundary.count = 12 ∧ P.innerSites.card = 6 ∧ k = 5) ∨
     (P.boundary.count = 13 ∧ P.innerSites.card = 5 ∧ k = 5)) := by
  apply five_branch_arithmetic P.diagram.within_budget P.innerSites_count
    (P.circle_card_le_inner C) hpre
  · intro hB hk
    subst k
    exact P.circle_card_lt_inner C D
      (six_circle_no_origin C hB (hguard_six hB rfl))
  · intro hB hk
    subst k
    exact P.circle_card_lt_inner C D
      (five_circle_no_origin C hB (hguard_five hB rfl))

/-- Identity of the single omitted site, on the original label type. This
also proves uniqueness among ALL sites, since boundary owners cannot cover
zero and every circle vertex was excluded with the same-origin budget. -/
theorem unique_actual_origin_site {k : ℕ} (C : SupportedCircle P k)
    (D : P.OriginFace)
    (homitted : (P.innerSites \ Finset.univ.image C.vertex).card ≤ 1)
    (hcircle : ∀ j, P.rho ^ 2 < sqNorm (P.diagram.center (C.vertex j))) :
    ∃! i, sqNorm (P.diagram.center i) ≤ P.rho ^ 2 := by
  classical
  let circle : Finset (Fin P.diagram.m) := Finset.univ.image C.vertex
  have hcircle' : ∀ i ∈ circle, P.rho ^ 2 < sqNorm (P.diagram.center i) := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact hcircle j
  obtain ⟨i, hi, hu⟩ := DiskCovering.N18.Lower.Classification.Origin.unique_omitted_origin P.innerSites circle
    D.face.val P.diagram.center D.weight (P.facePoint D.face) P.rho
    D.inner homitted hcircle' D.nonnegative D.mass D.barycenter_x D.barycenter_y
    (fun i hi => P.face_rods D.face hi)
  refine ⟨i, hi.2, ?_⟩
  intro j hj
  have hboundary : j ∉ P.diagram.toPreparedCover.boundaryOwners := by
    intro hb
    exact (not_lt_of_ge hj) (P.boundary_not_origin hb)
  have hjinner : j ∈ P.innerSites := by
    simp [innerSites, hboundary]
  have hjcircle : j ∉ circle := fun hc => (not_lt_of_ge hj) (hcircle' j hc)
  exact hu j ⟨Finset.mem_sdiff.mpr ⟨hjinner, hjcircle⟩, hj⟩

end StrictInput
end
end DiskCovering.N18.Lower.Classification
