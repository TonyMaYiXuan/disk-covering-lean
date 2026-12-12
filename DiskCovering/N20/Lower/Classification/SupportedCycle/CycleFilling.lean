module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.InnerFilling
public import DiskCovering.N20.Lower.Classification.SupportedCycle.ActualCycle
public import DiskCovering.N20.Lower.Classification.SupportedCycle.SideRing

@[expose] public section

/-! The actual nonzero supported cycle has its own uniquely selected,
purely III face filling. The mod-two chain and the coherent oriented ring
are derived from the original cycle, not supplied as extra geometric data. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle.GuardedCycle
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteCycleFilling Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} {D : Data R} (E : GuardedCycle D)

theorem step_ne (i : Fin E.k) : E.vertex i ≠ E.vertex (E.next i) := by
  intro he
  have h : (E.vertex i,E.vertex (E.next i)) ∈ innerBoundary D.prepared.center := E.cycle.edge_mem i
  rw [he] at h
  exact (innerBoundary_simple D.prepared.toPreparedCover).1 _ h

def chainEdge (i : Fin E.k) : ActualEdge D.prepared.center :=
  edgeOfFacePair D.prepared.toPreparedCover (E.face i)
    (E.vertex i) (E.vertex (E.next i)) (E.step_ne i) (E.left_mem i) (E.right_mem i)

theorem chainEdge_injective : Function.Injective E.chainEdge := by
  intro i j he
  have hp : s(E.vertex i,E.vertex (E.next i))=
      s(E.vertex j,E.vertex (E.next j)) := congrArg Subtype.val he
  rcases Sym2.eq_iff.mp hp with h | h
  · exact E.cycle.vertex_injective h.1
  · have hj := E.cycle.edge_mem j
    have hrev : (E.vertex (E.next i),E.vertex i) ∈ innerBoundary D.prepared.center := by
      simpa only [← h.1,← h.2] using hj
    exact False.elim ((innerBoundary_simple D.prepared.toPreparedCover).2
      _ _ (E.cycle.edge_mem i) hrev)

def chain : ActualEdge D.prepared.center → ZMod 2 := fun e =>
  ∑ i : Fin E.k, if E.chainEdge i=e then 1 else 0

theorem chain_apply (e : ActualEdge D.prepared.center) :
    E.chain e = if ∃ i,E.chainEdge i=e then 1 else 0 := by
  classical
  by_cases he : ∃ i,E.chainEdge i=e
  · obtain ⟨i,hi⟩ := he
    rw [ite_eq_left ⟨i,hi⟩,chain]
    have hs : (∑ j : Fin E.k,if E.chainEdge j=e then (1 : ZMod 2) else 0)=
        (if E.chainEdge i=e then 1 else 0) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        have hj : E.chainEdge j ≠ e := by
          intro hh
          exact hji (E.chainEdge_injective (hh.trans hi.symm))
        simp [hj]
      · simp
    simpa [hi] using hs
  · rw [ite_eq_right he,chain]
    apply Finset.sum_eq_zero
    intro i _
    have hi : E.chainEdge i ≠ e := fun h => he ⟨i,h⟩
    simp [hi]

theorem chain_nonzero_iff (e : ActualEdge D.prepared.center) :
    E.chain e ≠ 0 ↔ ∃ i : Fin E.k,e.val=s(E.vertex i,E.vertex (E.next i)) := by
  classical
  rw [E.chain_apply]
  have heq : (∃ i,E.chainEdge i=e) ↔
      ∃ i : Fin E.k,e.val=s(E.vertex i,E.vertex (E.next i)) := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,(congrArg Subtype.val hi).symm⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,Subtype.ext hi.symm⟩
  by_cases he : ∃ i,E.chainEdge i=e
  · rw [ite_eq_left he]
    exact ⟨fun _ => heq.mp he, fun _ => one_ne_zero⟩
  · rw [ite_eq_right he]
    exact ⟨fun h => False.elim (h rfl), fun h => False.elim (he (heq.mpr h))⟩

/-- The incidence sum closes by the same cyclic permutation of vertices.
This proof is valid over F₂ for every finite actual closed walk. -/
theorem chain_closed :
    (incidence (@actualEdgeSrc D.prepared.m D.prepared.center)
      (@actualEdgeDst D.prepared.m D.prepared.center)).mulVecLin E.chain=0 := by
  classical
  funext v
  change (∑ e : ActualEdge D.prepared.center,
    incidence actualEdgeSrc actualEdgeDst v e *
      (∑ i : Fin E.k,if E.chainEdge i=e then (1 : ZMod 2) else 0))=0
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsingle (i : Fin E.k) :
      (∑ e : ActualEdge D.prepared.center,
        incidence actualEdgeSrc actualEdgeDst v e*
          (if E.chainEdge i=e then (1 : ZMod 2) else 0))=
        incidence actualEdgeSrc actualEdgeDst v (E.chainEdge i) := by
    simp [eq_comm]
  simp_rw [hsingle]
  have hcolumn (i : Fin E.k) :
      incidence actualEdgeSrc actualEdgeDst v (E.chainEdge i)=
        (if v=E.vertex i then (1 : ZMod 2) else 0)+
        (if v=E.vertex (E.next i) then 1 else 0) := by
    unfold incidence
    have hmem : (v = actualEdgeSrc (E.chainEdge i) ∨ v = actualEdgeDst (E.chainEdge i)) ↔
        (v = E.vertex i ∨ v = E.vertex (E.next i)) := by
      rw [actualEdge_mem]
      change v ∈ s(E.vertex i,E.vertex (E.next i)) ↔ _
      exact Sym2.mem_iff
    simp only [hmem]
    by_cases hv : v=E.vertex i
    · have hv' : v ≠ E.vertex (E.next i) := by rw [hv]; exact E.step_ne i
      simp only [ite_eq_left hv, ite_eq_left (Or.inl hv), ite_eq_right hv', add_zero]
    · by_cases hv' : v=E.vertex (E.next i)
      · simp only [ite_eq_right hv, ite_eq_left hv', ite_eq_left (Or.inr hv'), zero_add]
      · simp only [ite_eq_right hv, ite_eq_right hv', ite_eq_right (not_or.mpr ⟨hv,hv'⟩),
          add_zero]
  simp_rw [hcolumn]
  rw [Finset.sum_add_distrib]
  have hrotate : (∑ i : Fin E.k,if v=E.vertex (E.next i) then (1 : ZMod 2) else 0)=
      ∑ i : Fin E.k,if v=E.vertex i then (1 : ZMod 2) else 0 :=
    Equiv.sum_comp E.next (fun i => if v=E.vertex i then (1 : ZMod 2) else 0)
  rw [hrotate]
  have hneg (z : ZMod 2) : z+z=0 := by
    calc
      z+z=z+ -z := congrArg (z+·) (ZMod.neg_eq_self_mod_two z).symm
      _=0 := add_neg_cancel z
  exact hneg _

theorem chain_zero_at_outer (e : ActualEdge D.prepared.center)
    (v : Fin D.prepared.m) (hve : v ∈ e.val)
    (hv : v ∈ unitBoundaryCells D.prepared.center) : E.chain e=0 := by
  classical
  by_contra hn
  obtain ⟨i,hi⟩ := (E.chain_nonzero_iff e).1 hn
  rw [hi,Sym2.mem_iff] at hve
  rcases hve with h | h
  · have hinner := mem_interiorSites.mp (E.vertex_inner i)
    exact hinner (h ▸ hv)
  · have hinner := mem_interiorSites.mp (E.vertex_inner (E.next i))
    exact hinner (h ▸ hv)

def fillingCoeff : ActualFace D.prepared.center → ZMod 2 :=
  Classical.choose (actual_cycle_existsUnique_filling D.prepared.toPreparedCover E.chain E.chain_closed)

theorem fillingCoeff_boundary :
    (∑ f,E.fillingCoeff f • actualEdgeFaceBoundary f)=E.chain :=
  (Classical.choose_spec (actual_cycle_existsUnique_filling
    D.prepared.toPreparedCover E.chain E.chain_closed)).1

def filling : Finset (ActualFace D.prepared.center) := selectedFilling E.fillingCoeff

theorem filling_all_inner (hRU : R ≤ radiusUpper) {f : ActualFace D.prepared.center}
    (hf : f ∈ E.filling) : ∀ v ∈ f.val,v ∉ unitBoundaryCells D.prepared.center :=
  selectedFilling_all_inner D hRU E.fillingCoeff E.chain E.fillingCoeff_boundary
    E.chain_zero_at_outer hf

theorem filling_boundary_apply (e : ActualEdge D.prepared.center) :
    (∑ f ∈ E.filling,actualEdgeFaceBoundary f e)=E.chain e := by
  have h := (selectedFilling_boundary E.fillingCoeff).trans E.fillingCoeff_boundary
  simpa only [filling,Finset.sum_apply] using congrFun h e

theorem filling_oriented_boundary :
    actualDirectedBoundary E.filling=
      Finset.univ.image (fun i : Fin E.k => (E.vertex i,E.vertex (E.next i))) ∨
    actualDirectedBoundary E.filling=
      Finset.univ.image (fun i : Fin E.k => (E.vertex (E.next i),E.vertex i)) := by
  apply actualSide_mod_ring_is_directed_ring D.prepared.general_position.injective
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three E.filling E.k_lower E.vertex
    E.cycle.vertex_injective
  · intro i
    exact ⟨E.step_ne i,(E.face i).witness,
      (E.face i).witness_mem D.prepared.general_position.no_three _ (E.left_mem i),
      (E.face i).witness_mem D.prepared.general_position.no_three _ (E.right_mem i)⟩
  · intro e
    rw [E.filling_boundary_apply]
    exact E.chain_nonzero_iff e

end
end DiskCovering.N20.Lower.Classification.SupportedCycle.GuardedCycle
