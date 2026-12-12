module

public import DiskCovering.N15.Lower.Classification.ActiveBoundary

@[expose] public section

/-!
The inner word along the actual active outer cycle.

At an active owner there are only the incoming and outgoing BBI faces.
Each actual BI edge has exactly two incident faces; distinct guards allow
at most one BII face at the owner.  Consequently the BBI inner label stays
unchanged at a nonguard and traverses precisely the corresponding original
inner-ring edge at a guard.  This proves the mixed annulus transitions
without assuming a mixed-face cycle or a link ordering.
-/

namespace DiskCovering.N15.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section
namespace ActualBoundaryData
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

/-- A BI edge has a second actual face distinct from any given incident
face.  The actual inner endpoint excludes an outer boundary edge. -/
theorem BI_other_face (hρ : ρ < radiusMajorant)
    (b : Fin D.boundaryCount) (u : Fin D.prepared.m) (hu : D.IsInner u)
    (f : D.ActualFace) (hbf : D.cycle.owner b ∈ f.val) (huf : u ∈ f.val) :
    ∃ g : D.ActualFace, g ≠ f ∧ D.cycle.owner b ∈ g.val ∧ u ∈ g.val := by
  classical
  let e : Finset (Fin D.prepared.m) := {D.cycle.owner b,u}
  have hbu : D.cycle.owner b ≠ u := by
    intro he
    rw [←he] at hu
    exact D.owner_not_inner b hu
  have he : e ∈ voronoiEdges D.prepared.center :=
    D.face_pair_is_actual_edge f e (by
      intro v hv
      simp only [e,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption) (by simp [e,hbu])
  have hnot : e ∉ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) := by
    simpa only [e,Finset.pair_comm] using
      (D.inner_edge_not_boundary (u := D.cycle.owner b) hu)
  have hcard := D.edge_face_incidence hρ e he
  simp only [hnot,ite_false] at hcard
  have hfound : ∃ g ∈ D.incidentFaces e,g ≠ f := by
    by_contra! hnone
    have hsub : D.incidentFaces e ⊆ {f} := by
      intro g hg
      exact Finset.mem_singleton.mpr (hnone g hg)
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hc
    change (D.incidentFaces e).card = 2 at hcard
    omega
  obtain ⟨g,hg,hgf⟩ := hfound
  have hsub := (Finset.mem_filter.mp hg).2
  exact ⟨g,hgf,hsub (by simp [e]),hsub (by simp [e])⟩

theorem activeCircleFace_right_owner (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (i : Fin D.activeCount) :
    D.cycle.owner (D.activeOwnerIndex i) ∈ (D.activeCircleFace hρ hB i).val.val := by
  rw [D.activeCircleFace_nodes]
  simp

theorem activeCircleFace_left_owner (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (i : Fin D.activeCount) :
    D.cycle.owner (D.activeOwnerIndex i) ∈
      (D.activeCircleFace hρ hB ((finRotate D.activeCount).symm i)).val.val := by
  rw [D.activeCircleFace_nodes,(finRotate D.activeCount).apply_symm_apply]
  simp

/-- Every actual ring guard survives the ear removal. -/
theorem cycleSupport_guard_active (hρ : ρ < radiusMajorant)
    (c : SimpleCycle D.reducedInnerEdges) (j : Fin c.length) :
    D.IsActiveOwner (D.cycleSupport c j).guard := by
  intro he
  let S := D.cycleSupport c j
  have hf := D.ear_only_face hρ S.guard he S.outside S.guard_mem
  have houter : c.vertex j ∈ D.prepared.toPreparedCover.boundaryOwners := by
    apply D.earSites_boundary S.guard
    rw [←hf]
    exact S.first_mem
  exact (D.reducedInnerEdge_inner (c.edge_mem j)).1 houter

def activeGuardIndex (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges) (j : Fin c.length) : Fin D.activeCount :=
  Classical.choose ((D.activeOwnerIndex_range hρ hB (D.cycleSupport c j).guard).mpr
    (D.cycleSupport_guard_active hρ c j))

theorem activeGuardIndex_spec (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges) (j : Fin c.length) :
    D.activeOwnerIndex (D.activeGuardIndex hρ hB c j) = (D.cycleSupport c j).guard :=
  Classical.choose_spec ((D.activeOwnerIndex_range hρ hB (D.cycleSupport c j).guard).mpr
    (D.cycleSupport_guard_active hρ c j))

theorem activeGuardIndex_injective (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges)
    (hcard : (guardOwners (D.supportedCycle c).guard).card = c.length) :
    Function.Injective (D.activeGuardIndex hρ hB c) := by
  intro i j hij
  apply D.cycleSupport_guard_injective c hcard
  change (D.cycleSupport c i).guard = (D.cycleSupport c j).guard
  rw [←D.activeGuardIndex_spec hρ hB c i,←D.activeGuardIndex_spec hρ hB c j,hij]

/-- Away from an actual guard, the second face of the incoming BI edge
must be the outgoing BBI face, and its inner label is therefore unchanged. -/
theorem active_nonguard_same_inner (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges) (hk45 : c.length = 4 ∨ c.length = 5)
    (hkI : c.length = D.innerCount)
    (hweight : (∑ j : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex j))
      (D.prepared.center (c.vertex (finRotate c.length j)))) ≠ 0)
    (i : Fin D.activeCount)
    (hnoguard : ∀ j : Fin c.length,(D.cycleSupport c j).guard ≠ D.activeOwnerIndex i) :
    D.activeCircleInner hρ hB ((finRotate D.activeCount).symm i) =
      D.activeCircleInner hρ hB i := by
  let l := D.activeCircleFace hρ hB ((finRotate D.activeCount).symm i)
  let r := D.activeCircleFace hρ hB i
  let u := D.BBI_inner l
  have hu := D.BBI_inner_spec l
  obtain ⟨g,hgl,hbg,hug⟩ := D.BI_other_face hρ (D.activeOwnerIndex i) u hu.1 l.val
    (D.activeCircleFace_left_owner hρ hB i) hu.2
  rcases D.BI_face_type g (D.activeOwnerIndex i) u hbg hu.1 hug with hg1 | hg2
  · have hgBII : g ∈ D.biiFaces :=
      (D.mem_biiFaces g).mpr ((D.faceOuterCount_one_iff g).mp hg1)
    obtain ⟨j,_,hj⟩ := D.biiFace_owner_eq_guard hρ c hk45 hkI hweight g hgBII
      (D.activeOwnerIndex i) hbg
    exact False.elim (hnoguard j hj.symm)
  · let g' : D.BBIFace := ⟨g,hg2⟩
    rcases D.BBI_at_active_owner hρ hB i g' hbg with hl | hr
    · exact False.elim (hgl (congrArg Subtype.val hl))
    · have hur : u ∈ r.val.val := by
        have hh := congrArg Subtype.val hr
        change g = r.val at hh
        rw [←hh]
        exact hug
      exact D.BBI_inner_unique r u hu.1 hur

/-- At a guard, both endpoints of its original inner-ring edge must occur
as the inner labels of the two adjacent active BBI faces.  Another BII face
is excluded by actual guard injectivity. -/
theorem active_guard_inner_pair (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges) (hk45 : c.length = 4 ∨ c.length = 5)
    (hkI : c.length = D.innerCount)
    (hweight : (∑ j : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex j))
      (D.prepared.center (c.vertex (finRotate c.length j)))) ≠ 0)
    (hcard : (guardOwners (D.supportedCycle c).guard).card = c.length)
    (i : Fin D.activeCount) (j : Fin c.length)
    (hguard : (D.cycleSupport c j).guard = D.activeOwnerIndex i) :
    (D.activeCircleInner hρ hB ((finRotate D.activeCount).symm i) = c.vertex j ∧
      D.activeCircleInner hρ hB i = c.vertex (finRotate c.length j)) ∨
    (D.activeCircleInner hρ hB ((finRotate D.activeCount).symm i) =
        c.vertex (finRotate c.length j) ∧
      D.activeCircleInner hρ hB i = c.vertex j) := by
  let S := D.cycleSupport c j
  let l := D.activeCircleFace hρ hB ((finRotate D.activeCount).symm i)
  let r := D.activeCircleFace hρ hB i
  have hS : S.outside ∈ D.biiFaces :=
    (D.mem_biiFaces _).mpr (S.outside_isBII (c.edge_mem j))
  have howner : D.cycle.owner (D.activeOwnerIndex i) ∈ S.outside.val := by
    rw [←hguard]
    exact S.guard_mem
  have end_mem (u : Fin D.prepared.m) (hu : D.IsInner u) (huS : u ∈ S.outside.val) :
      u = D.BBI_inner l ∨ u = D.BBI_inner r := by
    obtain ⟨g,hgS,hbg,hug⟩ := D.BI_other_face hρ (D.activeOwnerIndex i) u hu
      S.outside howner huS
    rcases D.BI_face_type g (D.activeOwnerIndex i) u hbg hu hug with hg1 | hg2
    · have hgBII : g ∈ D.biiFaces :=
        (D.mem_biiFaces g).mpr ((D.faceOuterCount_one_iff g).mp hg1)
      exact False.elim (hgS (D.biiFace_owner_unique hρ c hk45 hkI hweight hcard
        g S.outside hgBII hS (D.activeOwnerIndex i) hbg howner))
    · let g' : D.BBIFace := ⟨g,hg2⟩
      rcases D.BBI_at_active_owner hρ hB i g' hbg with hl | hr
      · left
        have hval : g = l.val := congrArg Subtype.val hl
        apply D.BBI_inner_unique l u hu
        rw [←hval]
        exact hug
      · right
        have hval : g = r.val := congrArg Subtype.val hr
        apply D.BBI_inner_unique r u hu
        rw [←hval]
        exact hug
  have hi := D.reducedInnerEdge_inner (c.edge_mem j)
  have hp := end_mem (c.vertex j) hi.1 S.first_mem
  have hq := end_mem (c.vertex (finRotate c.length j)) hi.2 S.second_mem
  have hpq := D.reducedInnerEdges_simple.1 _ (c.edge_mem j)
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact False.elim (hpq (hp.trans hq.symm))
  · exact Or.inl ⟨hp.symm,hq.symm⟩
  · exact Or.inr ⟨hq.symm,hp.symm⟩
  · exact False.elim (hpq (hp.trans hq.symm))

/-- Changes in the actual BBI inner word are exactly the original distinct
ring guards, with no additional mixed component or hidden transition. -/
theorem active_inner_change_iff_guard (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges) (hk45 : c.length = 4 ∨ c.length = 5)
    (hkI : c.length = D.innerCount)
    (hweight : (∑ j : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex j))
      (D.prepared.center (c.vertex (finRotate c.length j)))) ≠ 0)
    (hcard : (guardOwners (D.supportedCycle c).guard).card = c.length)
    (i : Fin D.activeCount) :
    D.activeCircleInner hρ hB ((finRotate D.activeCount).symm i) ≠ D.activeCircleInner hρ hB i ↔
      ∃ j : Fin c.length,(D.cycleSupport c j).guard = D.activeOwnerIndex i := by
  constructor
  · intro hne
    by_contra! hnone
    exact hne (D.active_nonguard_same_inner hρ hB c hk45 hkI hweight i hnone)
  · rintro ⟨j,hj⟩ he
    have hpair := D.active_guard_inner_pair hρ hB c hk45 hkI hweight hcard i j hj
    have hne := D.reducedInnerEdges_simple.1 _ (c.edge_mem j)
    rcases hpair with h | h
    · exact hne (h.1.symm.trans (he.trans h.2))
    · exact hne (h.2.symm.trans (he.symm.trans h.1))

end ActualBoundaryData
end
end DiskCovering.N15.Lower.Classification
