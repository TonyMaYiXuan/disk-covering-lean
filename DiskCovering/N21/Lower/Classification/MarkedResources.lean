module

public import DiskCovering.N21.Lower.Classification.ActualMarkedCapacity
public import DiskCovering.N21.Lower.Classification.MarkedResourcesFinite
public import DiskCovering.N21.Lower.Classification.B12Resources

@[expose] public section

/-! Finite origin-role classification of every actual support-owner map.
Surjectivity is proved from the physical support-owner image.  The finite
gate includes repeated labels and both incident edges of the one actual
origin-covering vertex; it does not presume seven distinct guards.
-/


namespace DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle
open Geometry.Basic (length)

open DiskCovering.N21.Lower.Classification.Capacity DiskCovering.N21.Lower.Classification.MarkedResources
open scoped BigOperators
noncomputable section
variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)
    (hR : R ≤ (upperRadius : ℝ))

def ownerCode (i : Fin C.cycle.length) : Fin C.K :=
  Classical.choose (C.support_owner_used i)

theorem ownerCode_spec (i : Fin C.cycle.length) :
    C.usedOwner (C.ownerCode i)=(C.support i).owner :=
  Classical.choose_spec (C.support_owner_used i)

theorem ownerCode_eq_iff (i : Fin C.cycle.length) (j : Fin C.K) :
    C.ownerCode i=j ↔ (C.support i).owner=C.usedOwner j := by
  constructor
  · intro h
    rw [← C.ownerCode_spec i, h]
  · intro h
    apply C.usedOwner_injective
    rw [C.ownerCode_spec i, h]

theorem ownerCode_surjective : Function.Surjective C.ownerCode := by
  intro j
  obtain ⟨i, hi⟩ := C.usedOwner_has_support j
  exact ⟨i, (C.ownerCode_eq_iff i j).mpr hi⟩

theorem codeKind_eq_markedKind (q : Fin C.cycle.length) (j : Fin C.K) :
    codeKind C.ownerCode q j=C.markedKind q j := by
  classical
  have hsel : C.ownerCode (C.selectedEdge j)=j :=
    (C.ownerCode_eq_iff _ _).mpr (C.selectedEdge_owner j)
  have hu : (∀ i i', C.ownerCode i=j → C.ownerCode i'=j → i=i') ↔ C.uniqueSupport j := by
    constructor
    · intro h i hi
      exact h i (C.selectedEdge j) ((C.ownerCode_eq_iff i j).mpr hi) hsel
    · intro h i i' hi hi'
      exact (h i ((C.ownerCode_eq_iff i j).mp hi)).trans
        (h i' ((C.ownerCode_eq_iff i' j).mp hi')).symm
  have hfull : (∀ i, C.ownerCode i=j → i=q ∨ finRotate C.cycle.length i=q) ↔
      C.allMarked q j := by
    simp only [C.ownerCode_eq_iff, allMarked, edgeMarked]
  by_cases hunique : C.uniqueSupport j
  · have hmarked : (∃ i, C.ownerCode i=j ∧ (i=q ∨ finRotate C.cycle.length i=q)) ↔
        C.edgeMarked q (C.selectedEdge j) := by
      constructor
      · rintro ⟨i, hi, hm⟩
        have he := hunique i ((C.ownerCode_eq_iff i j).mp hi)
        simpa only [edgeMarked, he] using hm
      · intro hm
        exact ⟨C.selectedEdge j, hsel, hm⟩
    simp only [codeKind, hu, hunique, ite_true, hmarked, markedKind]
  · simp only [codeKind, hu, hunique, ite_false, hfull, markedKind]

include hR in
/-- The grouped budget covers every actual assignment of the two incident
edges. The local gates apply after the real footprints and the common
arc partition have been proved. -/
theorem no_origin_vertex_of_resource_pattern
    (hpattern : (D.B=13 ∧ C.cycle.length=7 ∧ (C.K=6 ∨ C.K=7)) ∨
      (D.B=14 ∧ C.cycle.length=6 ∧ C.K=6))
    (q : Fin C.cycle.length) : D.rho < length (D.center (C.cycle.vertex q)) := by
  by_contra! hq
  have hreal := C.actual_marked_capacity hR q hq
  have hlines (j : Fin C.K) :
      capacity (C.markedKind q j) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j))+
        (1 : ℝ)*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j) ≤ (intercept (C.markedKind q j) : ℝ) :=
    intercept_line _ _ (C.marked_kind_domain hR q hq j)
  have hsum := priced_sum_le
    (fun j => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j))
    (fun j => capacity (C.markedKind q j) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)))
    (fun j => (intercept (C.markedKind q j) : ℝ)) 1
    (1-((D.B-C.K : ℕ) : ℝ)*arcCap) (by norm_num)
    (C.actualArcPartition hR).used_sum_lower hlines
  have hgate := finite_gate D.B C.cycle.length C.K hpattern C.ownerCode
    C.ownerCode_surjective q
  have hgateR : (budget D.B C.ownerCode q : ℝ)<1 := by exact_mod_cast hgate
  simp only [budget, Rat.cast_sub, Rat.cast_sum, Rat.cast_one, Rat.cast_mul,
    Rat.cast_natCast, C.codeKind_eq_markedKind] at hgateR
  have hcap : (Capacity.ScalarPointCertificate.rationalCap : ℝ)=arcCap := by
    norm_num [Capacity.ScalarPointCertificate.rationalCap, arcCap]
  rw [hcap] at hgateR
  linarith

include hR in
theorem b13_seven_no_origin (hB : D.B=13) (hk : C.cycle.length=7)
    (q : Fin C.cycle.length) : D.rho < length (D.center (C.cycle.vertex q)) := by
  have hr := C.b13_resource_pairs hR hB
  have hK : C.K=6 ∨ C.K=7 := by dsimp [DiskCovering.N21.Lower.Classification.ResourcePairs.Allowed13] at hr; omega
  exact C.no_origin_vertex_of_resource_pattern hR (Or.inl ⟨hB,hk,hK⟩) q

include hR in
theorem b14_six_no_origin (hB : D.B=14) (hk : C.cycle.length=6)
    (q : Fin C.cycle.length) : D.rho < length (D.center (C.cycle.vertex q)) := by
  have hr := C.b14_resource_pairs hR hB
  have hK : C.K=6 := by dsimp [DiskCovering.N21.Lower.Classification.ResourcePairs.Allowed14] at hr; omega
  exact C.no_origin_vertex_of_resource_pattern hR (Or.inr ⟨hB,hk,hK⟩) q

include hR in
theorem extra_origin_site_of_vertices_far
    (hv : ∀ i, D.rho < length (D.center (C.cycle.vertex i))) :
    ∃ a : Fin D.m, a ∈ D.interiorSites ∧ length (D.center a)≤D.rho ∧
      ∀ i, C.cycle.vertex i ≠ a := by
  obtain ⟨a,ha,hlen⟩ := D.actual_origin_center hR
  refine ⟨a,ha,hlen,?_⟩
  intro i hi
  have hh := hv i
  rw [hi] at hh
  exact not_lt_of_ge hlen hh

include hR in
theorem length_lt_interior_of_vertices_far
    (hv : ∀ i, D.rho < length (D.center (C.cycle.vertex i))) : C.cycle.length<D.I := by
  classical
  obtain ⟨a,ha,_,hoff⟩ := C.extra_origin_site_of_vertices_far hR hv
  let vertices := Finset.univ.image C.cycle.vertex
  have hnot : a ∉ vertices := by
    rintro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact hoff i hi
  have hsub : insert a vertices ⊆ D.interiorSites := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, C.vertex_is_interior i⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hc
  have hcard : vertices.card=C.cycle.length := by
    dsimp [vertices]
    rw [Finset.card_image_of_injective _ C.cycle.vertex_injective]
    simp
  rwa [hcard] at hc

include C hR in
theorem b13_exact_counts (hB : D.B=13) : D.I=8 ∧ D.m=21 := by
  have hr := C.b13_resource_pairs hR hB
  have hcount := D.boundary_add_interior
  have hbudget := D.within_budget
  have hlen := C.length_le_interior_sites
  change C.cycle.length≤D.I at hlen
  rcases hr with ⟨hk,_⟩ | ⟨hk,_⟩
  · have hstrict := C.length_lt_interior_of_vertices_far hR (C.b13_seven_no_origin hR hB hk)
    omega
  · omega

include C hR in
theorem b14_exact_counts (hB : D.B=14) : D.I=7 ∧ D.m=21 := by
  have hr := C.b14_resource_pairs hR hB
  have hcount := D.boundary_add_interior
  have hbudget := D.within_budget
  have hlen := C.length_le_interior_sites
  change C.cycle.length≤D.I at hlen
  rcases hr with ⟨hk,_⟩ | ⟨hk,_⟩
  · have hstrict := C.length_lt_interior_of_vertices_far hR (C.b14_six_no_origin hR hB hk)
    omega
  · omega

end
end DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle
