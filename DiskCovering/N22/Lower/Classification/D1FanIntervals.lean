module

public import DiskCovering.N22.Lower.Classification.OutsideFaceTypes
public import DiskCovering.N22.Lower.Classification.OwnerFanCapacity
meta import DiskCovering.N22.Lower.Classification.OutsideFaceTypes

@[expose] public section

/-!
Actual forward owner fans for B=13.  Every step is an original IOO face,
and every owner interval is an interval of the original unit-circle order.
Different C vertices cannot use the same outer boundary edge, because its
actual incident face is unique.  No abstract annulus word is an input.
-/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

def ownerSteps (a b : Fin D.B) : Fin D.B :=
  ⟨(b.val+D.B-a.val)%D.B,Nat.mod_lt _ D.boundary.count_pos⟩

theorem ownerAdvance_steps (hb : D.B=13 ∨ D.B=14) (a b : Fin D.B) :
    D.ownerAdvance a (D.ownerSteps a b).val=b := by
  have h : ∀ n:ℕ,n=13 ∨ n=14 → ∀ a b:Fin n,
      (finRotate n)^[(b.val+n-a.val)%n] a=b := by
    intro n hn
    rcases hn with rfl | rfl <;> native_decide
  exact h D.B hb a b

theorem ownerSteps_zero_iff (hb : D.B=13 ∨ D.B=14) (a b : Fin D.B) :
    (D.ownerSteps a b).val=0 ↔ a=b := by
  constructor
  · intro h
    have hcorrect := D.ownerAdvance_steps hb a b
    rw [h,D.ownerAdvance_zero] at hcorrect
    exact hcorrect
  · rintro rfl
    have hnum : a.val+D.B-a.val=D.B := by omega
    simp only [ownerSteps,hnum,Nat.mod_self]

theorem ownerAdvance_ne_before_steps (hb : D.B=13 ∨ D.B=14)
    (a b : Fin D.B) {t : ℕ} (ht : t<(D.ownerSteps a b).val) :
    D.ownerAdvance a t≠b := by
  intro heq
  let s := D.ownerSteps a b
  let u : Fin D.B := ⟨t,lt_trans ht s.isLt⟩
  have hu : D.ownerAdvance a u.val=D.ownerAdvance a s.val :=
    heq.trans (D.ownerAdvance_steps hb a b).symm
  have hus : u=s := D.ownerAdvance_injective_before hb a (le_refl D.B) hu
  have hval := congrArg Fin.val hus
  change t=s.val at hval
  omega

theorem ownerSteps_lift (hb : D.B=13 ∨ D.B=14) (a b : Fin D.B) :
    (D.ownerSteps a b).val+a.val=b.val+D.B*(if b.val<a.val then 1 else 0) := by
  have h : ∀ n:ℕ,n=13 ∨ n=14 → ∀ a b:Fin n,
      (b.val+n-a.val)%n+a.val=b.val+n*(if b.val<a.val then 1 else 0) := by
    intro n hn
    rcases hn with rfl | rfl <;> native_decide
  exact h D.B hb a b

namespace ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def fanSteps (i : Fin C.cycle.length) : ℕ :=
  (D.ownerSteps (C.previousOwner i) (C.nextOwner i)).val

def fanEdgeOwners (i : Fin C.cycle.length) : Finset (Fin D.B) :=
  D.ownerWindow (C.previousOwner i) (C.fanSteps i)

def fanOwners (i : Fin C.cycle.length) : Finset (Fin D.B) :=
  D.ownerWindow (C.previousOwner i) (C.fanSteps i+1)

theorem fanSteps_lt_boundary (i : Fin C.cycle.length) : C.fanSteps i<D.B :=
  (D.ownerSteps (C.previousOwner i) (C.nextOwner i)).isLt

theorem previous_next (i : Fin C.cycle.length) :
    C.previous (finRotate C.cycle.length i)=i :=
  (finRotate C.cycle.length).symm_apply_apply i

theorem thirteen_fan_neighbor (hB : D.B=13) (hk : C.cycle.length=8)
    (i : Fin C.cycle.length) (t : ℕ) (ht : t≤C.fanSteps i) :
    VoronoiAdjacent D.center (C.cycle.vertex i)
      (D.boundary.owner (D.ownerAdvance (C.previousOwner i) t)) := by
  induction t with
  | zero =>
    let S := C.support (C.previous i)
    have ha : C.cycle.vertex i∈S.outside.val := by
      rw [S.outside_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (congrArg C.cycle.vertex
        (C.next_previous i).symm)))
    have ho : D.boundary.owner (C.previousOwner i)∈S.outside.val := by
      change D.boundary.owner S.owner∈S.outside.val
      rw [S.outside_eq]
      simp
    have hne : C.cycle.vertex i≠D.boundary.owner (C.previousOwner i) := by
      intro h
      exact C.vertex_is_interior i (h.symm ▸ D.owner_mem_boundaryOwners _)
    simpa only [D.ownerAdvance_zero] using
      (show VoronoiAdjacent D.center (C.cycle.vertex i) (D.boundary.owner (C.previousOwner i))
        from ⟨hne,D.witness S.outside,D.witness_nearest S.outside ha,
          D.witness_nearest S.outside ho⟩)
  | succ t ih =>
    have ht' : t<C.fanSteps i := by omega
    have hadj := ih (by omega)
    obtain ⟨f,hf⟩ := D.exists_positive_face_at_interior_edge
      (C.cycle.vertex i) (D.boundary.owner (D.ownerAdvance (C.previousOwner i) t))
      (C.vertex_is_interior i) hadj
    have hstop := D.ownerAdvance_ne_before_steps (Or.inl hB)
      (C.previousOwner i) (C.nextOwner i) ht'
    have hface := C.thirteen_positive_cross_face_step hB
      (C.thirteen_eight_origin_off hB hk) (C.thirteen_eight_complete_count hB hk).2.2
      i (D.ownerAdvance (C.previousOwner i) t) hstop f hf
    rw [D.ownerAdvance_succ]
    refine ⟨?_,D.witness f,D.witness_nearest f ?_,D.witness_nearest f ?_⟩
    · intro h
      exact C.vertex_is_interior i (h.symm ▸ D.owner_mem_boundaryOwners _)
    · rw [hface]; simp
    · rw [hface]; simp

/-- Every successive original owner pair in the forward interval is an
actual IOO face at the same original C vertex. -/
theorem thirteen_fan_face (hB : D.B=13) (hk : C.cycle.length=8)
    (i : Fin C.cycle.length) (t : ℕ) (ht : t<C.fanSteps i) :
    ∃ f:D.Face,f.val={C.cycle.vertex i,
      D.boundary.owner (D.ownerAdvance (C.previousOwner i) t),
      D.boundary.owner (D.ownerAdvance (C.previousOwner i) (t+1))} := by
  obtain ⟨f,hf⟩ := D.exists_positive_face_at_interior_edge
    (C.cycle.vertex i) (D.boundary.owner (D.ownerAdvance (C.previousOwner i) t))
    (C.vertex_is_interior i) (C.thirteen_fan_neighbor hB hk i t ht.le)
  have hstop := D.ownerAdvance_ne_before_steps (Or.inl hB)
    (C.previousOwner i) (C.nextOwner i) ht
  refine ⟨f,?_⟩
  rw [D.ownerAdvance_succ]
  exact C.thirteen_positive_cross_face_step hB (C.thirteen_eight_origin_off hB hk)
    (C.thirteen_eight_complete_count hB hk).2.2 i _ hstop f hf

theorem thirteen_actual_fan (hB : D.B=13) (hk : C.cycle.length=8)
    (i : Fin C.cycle.length) : D.OwnerFanAt (C.cycle.vertex i) (C.fanOwners i) := by
  intro o ho
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ho
  have ht : t.val≤C.fanSteps i := by omega
  have hadj := C.thirteen_fan_neighbor hB hk i t.val ht
  obtain ⟨f,hf,ho⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face D.normalizedCover
    (C.vertex_is_interior i) (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj)
  exact ⟨f,hf,ho⟩

theorem fanEdgeOwners_card (hB : D.B=13) (i : Fin C.cycle.length) :
    (C.fanEdgeOwners i).card=C.fanSteps i :=
  D.ownerWindow_card (Or.inl hB) _ (C.fanSteps_lt_boundary i).le

theorem fanOwners_card (hB : D.B=13) (i : Fin C.cycle.length) :
    (C.fanOwners i).card=C.fanSteps i+1 :=
  D.ownerWindow_card (Or.inl hB) _ (by have h := C.fanSteps_lt_boundary i; omega)

theorem previousOwner_mem_fan (i : Fin C.cycle.length) :
    C.previousOwner i∈C.fanOwners i := by
  exact Finset.mem_image.mpr ⟨⟨0,by omega⟩,Finset.mem_univ _,D.ownerAdvance_zero _⟩

theorem nextOwner_mem_fan (hB : D.B=13) (i : Fin C.cycle.length) :
    C.nextOwner i∈C.fanOwners i := by
  exact Finset.mem_image.mpr ⟨⟨C.fanSteps i,by omega⟩,Finset.mem_univ _,
    D.ownerAdvance_steps (Or.inl hB) _ _⟩

theorem thirteen_fanSteps_le_three (hB : D.B=13) (hk : C.cycle.length=8)
    (i : Fin C.cycle.length) : C.fanSteps i≤3 := by
  by_contra h
  have hcard : 5≤(C.fanOwners i).card := by rw [C.fanOwners_card hB]; omega
  exact C.d1_five_owner_fan_impossible hB i (C.fanOwners i) hcard
    (C.thirteen_actual_fan hB hk i)

/-- The same actual boundary edge cannot be assigned to fans at different
C vertices.  The circle switch certifies uniqueness of its actual face. -/
theorem thirteen_fan_step_owner_injective (hB : D.B=13) (hk : C.cycle.length=8)
    (i j : Fin C.cycle.length) (t u : ℕ)
    (ht : t<C.fanSteps i) (hu : u<C.fanSteps j)
    (heq : D.ownerAdvance (C.previousOwner i) t=D.ownerAdvance (C.previousOwner j) u) :
    i=j := by
  obtain ⟨f,hf⟩ := C.thirteen_fan_face hB hk i t ht
  obtain ⟨g,hg⟩ := C.thirteen_fan_face hB hk j u hu
  let o := D.ownerAdvance (C.previousOwner i) t
  have hi : f.val={C.cycle.vertex i,D.boundary.owner o,D.boundary.owner (D.boundary.next o)} := by
    simpa only [D.ownerAdvance_succ] using hf
  have hj : g.val={C.cycle.vertex j,D.boundary.owner o,D.boundary.owner (D.boundary.next o)} := by
    simpa only [D.ownerAdvance_succ,← heq] using hg
  have hne : D.boundary.owner o≠D.boundary.owner (D.boundary.next o) :=
    D.boundary.neighbor_labels_ne (by change 1 < D.B; omega) o
  have hfg : f=g := DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique D.normalizedCover
    hne (D.boundary.switch_unit o) (D.boundary.switch_cells o).1
    (D.boundary.switch_cells o).2 f g (by rw [hi]; simp) (by rw [hi]; simp)
    (by rw [hj]; simp) (by rw [hj]; simp)
  have hmem : C.cycle.vertex i∈g.val := by rw [← hfg,hi]; simp
  rw [hj] at hmem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact C.cycle.vertex_injective h
  · exact False.elim (C.vertex_is_interior i (h.symm ▸ D.owner_mem_boundaryOwners _))
  · exact False.elim (C.vertex_is_interior i (h.symm ▸ D.owner_mem_boundaryOwners _))

theorem thirteen_fan_intervals_disjoint (hB : D.B=13) (hk : C.cycle.length=8)
    {i j : Fin C.cycle.length} (hij : i≠j) :
    Disjoint (C.fanEdgeOwners i) (C.fanEdgeOwners j) := by
  apply Finset.disjoint_left.mpr
  intro o hoi hoj
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hoi
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hoj
  exact hij (C.thirteen_fan_step_owner_injective hB hk i j t.val u.val t.isLt u.isLt
    (ht.trans hu.symm))

theorem thirteen_fanSteps_sum_le_boundary (hB : D.B=13) (hk : C.cycle.length=8) :
    (∑ i,C.fanSteps i)≤D.B := by
  let map : (Σ i:Fin C.cycle.length,Fin (C.fanSteps i)) → Fin D.B :=
    fun p => D.ownerAdvance (C.previousOwner p.1) p.2.val
  have hinj : Function.Injective map := by
    rintro ⟨i,t⟩ ⟨j,u⟩ heq
    have hij := C.thirteen_fan_step_owner_injective hB hk i j t.val u.val t.isLt u.isLt heq
    subst j
    have htu : t=u := by
      apply Fin.ext
      let t' : Fin D.B := ⟨t.val,lt_trans t.isLt (C.fanSteps_lt_boundary i)⟩
      let u' : Fin D.B := ⟨u.val,lt_trans u.isLt (C.fanSteps_lt_boundary i)⟩
      have h : t'=u' := D.ownerAdvance_injective_before (Or.inl hB)
        (C.previousOwner i) (le_refl D.B) heq
      exact congrArg (fun k : Fin D.B => k.val) h
    subst u
    rfl
  have h := Fintype.card_le_of_injective map hinj
  simpa only [Fintype.card_sigma,Fintype.card_fin] using h

theorem fanSteps_sum_multiple (hB : D.B=13) :
    ∃ w:ℕ,(∑ i,C.fanSteps i)=D.B*w := by
  let w := ∑ i:Fin C.cycle.length,
    if (C.nextOwner i).val<(C.previousOwner i).val then 1 else 0
  refine ⟨w,?_⟩
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => D.ownerSteps_lift (Or.inl hB) (C.previousOwner i) (C.nextOwner i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  have hp : (∑ i:Fin C.cycle.length,(C.previousOwner i).val)=
      ∑ i:Fin C.cycle.length,(C.nextOwner i).val := by
    exact Equiv.sum_comp (finRotate C.cycle.length).symm
      (fun i => (C.nextOwner i).val)
  change (∑ i,C.fanSteps i)+(∑ i,(C.previousOwner i).val)=
    (∑ i,(C.nextOwner i).val)+D.B*w at h
  rw [hp] at h
  omega

theorem fanSteps_sum_pos (hB : D.B=13) (hK : 2≤C.K) : 0<∑ i,C.fanSteps i := by
  by_contra hn
  have hz : (∑ i,C.fanSteps i)=0 := by omega
  have hzEach (i:Fin C.cycle.length) : C.fanSteps i=0 := by
    have hle : C.fanSteps i≤∑ j,C.fanSteps j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hstep (i:Fin C.cycle.length) : C.nextOwner i=C.nextOwner (finRotate C.cycle.length i) := by
    have hsame := (D.ownerSteps_zero_iff (Or.inl hB)
      (C.previousOwner (finRotate C.cycle.length i))
      (C.nextOwner (finRotate C.cycle.length i))).mp (hzEach _)
    change C.nextOwner (C.previous (finRotate C.cycle.length i))=
      C.nextOwner (finRotate C.cycle.length i) at hsame
    rwa [C.previous_next] at hsame
  have hconstant := constant_of_finRotate C.cycle.length_pos C.nextOwner hstep
  have hsub : C.supportOwners⊆{C.nextOwner ⟨0,C.cycle.length_pos⟩} := by
    intro o ho
    obtain ⟨i,hi⟩ := (C.mem_supportOwners o).mp ho
    exact Finset.mem_singleton.mpr (hi.symm.trans (hconstant i))
  have hcard := Finset.card_le_card hsub
  change C.supportOwners.card≤1 at hcard
  change 2≤C.supportOwners.card at hK
  omega

/-- The actual fans go around the original owner circle exactly once. -/
theorem thirteen_fanSteps_sum (hB : D.B=13) (hk : C.cycle.length=8) (hK : 2≤C.K) :
    (∑ i,C.fanSteps i)=D.B := by
  obtain ⟨w,hw⟩ := C.fanSteps_sum_multiple hB
  have hpos := C.fanSteps_sum_pos hB hK
  have hle := C.thirteen_fanSteps_sum_le_boundary hB hk
  rw [hB] at hw hle ⊢
  omega

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification
