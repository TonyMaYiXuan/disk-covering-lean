module

public import DiskCovering.N22.Lower.Classification.D3CoreCycle
public import DiskCovering.N22.Lower.Classification.NormalFormScalarGates

@[expose] public section

/-!
Actual IOO fans on the D3 core owner circle.  A core step is either one
original boundary step or the chord across the one actual BBB ear.  Its
positive owner edge is an edge of the same actual IOO face.  Uniqueness
of a positive actual face makes the fans disjoint, including at the ear
chord.  The integer lifts then force one complete turn of the core.
-/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

namespace OwnerCoreCycle

variable {D : StrictVoronoiCover} (O : OwnerCoreCycle D) (C : D.ActualAngularCycle)

def fanStart (i : Fin C.cycle.length) : Fin O.count := O.supportIndex C (C.previous i)

def fanSteps (i : Fin C.cycle.length) : ℕ :=
  (O.steps (O.fanStart C i) (O.supportIndex C i)).val

def fanOwners (i : Fin C.cycle.length) : Finset (Fin D.B) :=
  Finset.univ.image (fun t:Fin (O.fanSteps C i+1) =>
    O.owner (O.advance (O.fanStart C i) t.val))

theorem fanStart_owner (i : Fin C.cycle.length) :
    O.owner (O.fanStart C i)=C.previousOwner i := O.support_owner C (C.previous i)

theorem fanSteps_lt_count (i : Fin C.cycle.length) : O.fanSteps C i<O.count :=
  (O.steps (O.fanStart C i) (O.supportIndex C i)).isLt

theorem fanSteps_pos (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) : 0<O.fanSteps C i := by
  have hK := C.d3_seven_owner_count hB hk
  by_contra hn
  have hz : O.fanSteps C i=0 := by omega
  have he := (O.steps_zero_iff (O.fanStart C i) (O.supportIndex C i)).mp hz
  exact C.previous_ne_self i (O.supportIndex_injective C (by omega) he)

theorem fan_end (i : Fin C.cycle.length) :
    O.advance (O.fanStart C i) (O.fanSteps C i)=O.supportIndex C i :=
  O.advance_steps _ _

theorem fan_last_step (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) :
    finRotate O.count (O.advance (O.fanStart C i) (O.fanSteps C i-1))=
      O.supportIndex C i := by
  rw [← O.advance_succ]
  have hp := O.fanSteps_pos C hB hk i
  have ht : O.fanSteps C i-1+1=O.fanSteps C i := by omega
  rw [ht,O.fan_end C]

theorem fan_neighbor (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) (t : ℕ) (ht : t≤O.fanSteps C i) :
    VoronoiAdjacent D.center (C.cycle.vertex i)
      (D.boundary.owner (O.owner (O.advance (O.fanStart C i) t))) := by
  induction t with
  | zero =>
    let S := C.support (C.previous i)
    have ha : C.cycle.vertex i∈S.outside.val := by
      rw [S.outside_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl
        (congrArg C.cycle.vertex (C.next_previous i).symm)))
    have ho : D.boundary.owner (C.previousOwner i)∈S.outside.val := by
      change D.boundary.owner S.owner∈S.outside.val
      rw [S.outside_eq]
      simp
    have hne : C.cycle.vertex i≠D.boundary.owner (C.previousOwner i) := by
      intro h
      exact C.vertex_is_interior i (h.symm ▸ D.owner_mem_boundaryOwners _)
    simpa only [O.advance_zero,O.fanStart_owner C] using
      (show VoronoiAdjacent D.center (C.cycle.vertex i)
        (D.boundary.owner (C.previousOwner i)) from
        ⟨hne,D.witness S.outside,D.witness_nearest S.outside ha,
          D.witness_nearest S.outside ho⟩)
  | succ t ih =>
    have ht' : t<O.fanSteps C i := by omega
    have hadj := ih (by omega)
    obtain ⟨f,hf⟩ := D.exists_positive_face_at_interior_edge
      (C.cycle.vertex i) (D.boundary.owner (O.owner (O.advance (O.fanStart C i) t)))
      (C.vertex_is_interior i) hadj
    have hstop := O.advance_ne_before_steps (O.fanStart C i) (O.supportIndex C i) ht'
    have hface := O.positive_cross_face_step C hB hk i _ hstop f hf
    rw [O.advance_succ]
    refine ⟨?_,D.witness f,D.witness_nearest f ?_,D.witness_nearest f ?_⟩
    · intro h
      exact C.vertex_is_interior i (h.symm ▸ D.owner_mem_boundaryOwners _)
    · rw [hface]; simp
    · rw [hface]; simp

/-- The positive owner edge is retained.  It is essential for uniqueness
at the skipped-ear chord, which is not an edge on the original circle. -/
theorem fan_face_positive (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) (t : ℕ) (ht : t<O.fanSteps C i) :
    ∃ f:D.Face,
      f.val={C.cycle.vertex i,
        D.boundary.owner (O.owner (O.advance (O.fanStart C i) t)),
        D.boundary.owner (O.owner (O.advance (O.fanStart C i) (t+1)))} ∧
      (D.boundary.owner (O.owner (O.advance (O.fanStart C i) t)),
        D.boundary.owner (O.owner (O.advance (O.fanStart C i) (t+1))))
        ∈f.positiveEdges := by
  obtain ⟨f,hf⟩ := D.exists_positive_face_at_interior_edge
    (C.cycle.vertex i) (D.boundary.owner (O.owner (O.advance (O.fanStart C i) t)))
    (C.vertex_is_interior i) (O.fan_neighbor C hB hk i t ht.le)
  have hstop := O.advance_ne_before_steps (O.fanStart C i) (O.supportIndex C i) ht
  have hface := O.positive_cross_face_step C hB hk i _ hstop f hf
  rw [← O.advance_succ] at hface
  refine ⟨f,hface,?_⟩
  obtain ⟨z,haz,hoz,hfz,hop,_⟩ := DiskCovering.N22.Lower.Classification.ActualFace.next_positive_edges f _ hf
  have hz : z∈f.val := by rw [hfz]; simp
  rw [hface] at hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with hz | hz | hz
  · exact False.elim (haz hz.symm)
  · exact False.elim (hoz hz.symm)
  · simpa only [hz] using hop

theorem fan_face (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) (t : ℕ) (ht : t<O.fanSteps C i) :
    ∃ f:D.Face,f.val={C.cycle.vertex i,
      D.boundary.owner (O.owner (O.advance (O.fanStart C i) t)),
      D.boundary.owner (O.owner (O.advance (O.fanStart C i) (t+1)))} := by
  obtain ⟨f,hf,_⟩ := O.fan_face_positive C hB hk i t ht
  exact ⟨f,hf⟩

theorem fan_step_injective (hB : D.B=14) (hk : C.cycle.length=7)
    (i j : Fin C.cycle.length) (t u : ℕ)
    (ht : t<O.fanSteps C i) (hu : u<O.fanSteps C j)
    (heq : O.advance (O.fanStart C i) t=O.advance (O.fanStart C j) u) : i=j := by
  obtain ⟨f,hf,hfp⟩ := O.fan_face_positive C hB hk i t ht
  obtain ⟨g,hg,hgp⟩ := O.fan_face_positive C hB hk j u hu
  have hnext : O.advance (O.fanStart C i) (t+1)=
      O.advance (O.fanStart C j) (u+1) := by
    rw [O.advance_succ,O.advance_succ,heq]
  have hfg : f=g := positive_actual_edge_unique D.distinct
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three f g _ hfp
    (by simpa only [heq,hnext] using hgp)
  have hi : C.cycle.vertex i∈g.val := by rw [← hfg,hf]; simp
  rw [hg] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi | hi | hi
  · exact C.cycle.vertex_injective hi
  · exact False.elim (C.vertex_is_interior i (hi.symm ▸ D.owner_mem_boundaryOwners _))
  · exact False.elim (C.vertex_is_interior i (hi.symm ▸ D.owner_mem_boundaryOwners _))

theorem fanSteps_sum_le (hB : D.B=14) (hk : C.cycle.length=7) :
    (∑ i,O.fanSteps C i)≤O.count := by
  let map : (Σ i:Fin C.cycle.length,Fin (O.fanSteps C i)) → Fin O.count :=
    fun p => O.advance (O.fanStart C p.1) p.2.val
  have hinj : Function.Injective map := by
    rintro ⟨i,t⟩ ⟨j,u⟩ heq
    have hij := O.fan_step_injective C hB hk i j t.val u.val t.isLt u.isLt heq
    subst j
    have htu : t=u := O.advance_injective_before (O.fanStart C i)
      (O.fanSteps_lt_count C i).le heq
    subst u
    rfl
  have h := Fintype.card_le_of_injective map hinj
  simpa only [Fintype.card_sigma,Fintype.card_fin] using h

theorem fanSteps_sum_multiple : ∃ w:ℕ,(∑ i,O.fanSteps C i)=O.count*w := by
  let w := ∑ i:Fin C.cycle.length,
    if (O.supportIndex C i).val<(O.fanStart C i).val then 1 else 0
  refine ⟨w,?_⟩
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => O.steps_lift (O.fanStart C i) (O.supportIndex C i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  have hp : (∑ i:Fin C.cycle.length,(O.fanStart C i).val)=
      ∑ i:Fin C.cycle.length,(O.supportIndex C i).val :=
    Equiv.sum_comp (finRotate C.cycle.length).symm (fun i => (O.supportIndex C i).val)
  change (∑ i,O.fanSteps C i)+(∑ i,(O.fanStart C i).val)=
    (∑ i,(O.supportIndex C i).val)+O.count*w at h
  rw [hp] at h
  omega

theorem fanSteps_sum (hB : D.B=14) (hk : C.cycle.length=7) :
    (∑ i,O.fanSteps C i)=O.count := by
  obtain ⟨w,hw⟩ := O.fanSteps_sum_multiple C
  have hle := O.fanSteps_sum_le C hB hk
  have hpos : 0<∑ i,O.fanSteps C i := by
    let i : Fin C.cycle.length := ⟨0,C.cycle.length_pos⟩
    have hi := O.fanSteps_pos C hB hk i
    have hs : O.fanSteps C i≤∑ j,O.fanSteps C j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  rcases O.count_cases with hc | hc <;> rw [hc] at hw hle ⊢ <;> omega

theorem fan_interior_not_support (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) (t : ℕ) (ht0 : 0<t) (ht : t<O.fanSteps C i) :
    O.owner (O.advance (O.fanStart C i) t)∉C.supportOwners := by
  intro ho
  obtain ⟨j,hj⟩ := (C.mem_supportOwners _).mp ho
  have hjend : O.supportIndex C j=O.advance (O.fanStart C i) t :=
    O.owner_injective ((O.support_owner C j).trans hj)
  have hedge : O.advance (O.fanStart C j) (O.fanSteps C j-1)=
      O.advance (O.fanStart C i) (t-1) := by
    apply (finRotate O.count).injective
    rw [O.fan_last_step C hB hk,← O.advance_succ]
    have ht' : t-1+1=t := by omega
    rw [ht',hjend]
  have hjpos := O.fanSteps_pos C hB hk j
  have hji := O.fan_step_injective C hB hk j i _ _ (by omega) (by omega) hedge
  subst j
  exact O.advance_ne_before_steps (O.fanStart C i) (O.supportIndex C i) ht hjend.symm

theorem fan_support_endpoints (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) (t : ℕ) (ht : t≤O.fanSteps C i)
    (hs : O.owner (O.advance (O.fanStart C i) t)∈C.supportOwners) :
    t=0 ∨ t=O.fanSteps C i := by
  by_cases hz : t=0
  · exact Or.inl hz
  by_cases he : t=O.fanSteps C i
  · exact Or.inr he
  · exact False.elim (O.fan_interior_not_support C hB hk i t (by omega) (by omega) hs)

theorem actual_fan (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) : D.OwnerFanAt (C.cycle.vertex i) (O.fanOwners C i) := by
  intro o ho
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ho
  have ht : t.val≤O.fanSteps C i := by omega
  have hadj := O.fan_neighbor C hB hk i t.val ht
  obtain ⟨f,hf,ho⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face D.normalizedCover
    (C.vertex_is_interior i) (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj)
  exact ⟨f,hf,ho⟩

theorem fanOwners_card (i : Fin C.cycle.length) :
    (O.fanOwners C i).card=O.fanSteps C i+1 := by
  have hinj : Function.Injective (fun t:Fin (O.fanSteps C i+1) =>
      O.owner (O.advance (O.fanStart C i) t.val)) :=
    O.owner_injective.comp (O.advance_injective_before (O.fanStart C i)
      (by have h := O.fanSteps_lt_count C i; omega))
  rw [fanOwners,Finset.card_image_of_injective _ hinj]
  simp

theorem previousOwner_mem_fan (i : Fin C.cycle.length) :
    C.previousOwner i∈O.fanOwners C i :=
  Finset.mem_image.mpr ⟨⟨0,by omega⟩,Finset.mem_univ _,
    by simpa only [O.advance_zero] using O.fanStart_owner C i⟩

theorem nextOwner_mem_fan (i : Fin C.cycle.length) :
    C.nextOwner i∈O.fanOwners C i :=
  Finset.mem_image.mpr ⟨⟨O.fanSteps C i,by omega⟩,Finset.mem_univ _,
    by rw [O.fan_end C,O.support_owner C]⟩

theorem fan_support_set (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) :
    O.fanOwners C i∩C.supportOwners={C.previousOwner i,C.nextOwner i} := by
  ext o
  constructor
  · intro ho
    obtain ⟨t,_,hto⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ho).1
    have hs := (Finset.mem_inter.mp ho).2
    have ht : t.val≤O.fanSteps C i := by omega
    rcases O.fan_support_endpoints C hB hk i t.val ht (hto.symm ▸ hs) with hz | he
    · apply Finset.mem_insert.mpr
      left
      exact hto.symm.trans (by simpa only [hz,O.advance_zero] using O.fanStart_owner C i)
    · apply Finset.mem_insert.mpr
      right
      apply Finset.mem_singleton.mpr
      exact hto.symm.trans (by rw [he,O.fan_end C,O.support_owner C])
  · intro ho
    rcases Finset.mem_insert.mp ho with rfl | ho
    · exact Finset.mem_inter.mpr ⟨O.previousOwner_mem_fan C i,
        (C.mem_supportOwners _).mpr ⟨C.previous i,rfl⟩⟩
    · have he := Finset.mem_singleton.mp ho
      subst o
      exact Finset.mem_inter.mpr ⟨O.nextOwner_mem_fan C i,
        (C.mem_supportOwners _).mpr ⟨i,rfl⟩⟩

theorem fan_support_card (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) : (O.fanOwners C i∩C.supportOwners).card=2 := by
  rw [O.fan_support_set C hB hk]
  have hK := C.d3_seven_owner_count hB hk
  exact Finset.card_pair (C.equal_count_incident_different (by omega) i)

theorem fanSteps_le_four (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) : O.fanSteps C i≤4 := by
  by_contra hn
  have hcard : 6≤(O.fanOwners C i).card := by rw [O.fanOwners_card C]; omega
  exact C.d3_six_owner_fan_impossible hB i (O.fanOwners C i) hcard
    (O.actual_fan C hB hk i)

theorem fanSteps_le_three (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) : O.fanSteps C i≤3 := by
  have hfour := O.fanSteps_le_four C hB hk i
  by_contra hn
  have he : O.fanSteps C i=4 := by omega
  exact C.d3_three_gap_fan_impossible hB hk (C.d3_seven_owner_count hB hk)
    i (O.fanOwners C i) (by rw [O.fanOwners_card C,he])
    (O.fan_support_card C hB hk i) (O.actual_fan C hB hk i)

end OwnerCoreCycle
end
end DiskCovering.N22.Lower.Classification
