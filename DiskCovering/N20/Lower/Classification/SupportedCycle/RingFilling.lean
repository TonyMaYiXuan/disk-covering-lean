module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.InnerFilling
public import DiskCovering.N20.Lower.Classification.SupportedCycle.SideRing

@[expose] public section

/-! The unique actual face filling of an arbitrary simple cycle in the
actual Voronoi graph.  The supplied data are only the literal cycle labels
and their true adjacencies; no disk, Jordan separation, or face filling is
part of the input.  In particular this construction applies to a three-clique.
-/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Basic (PreparedCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical
noncomputable section

structure ActualRing {N : ℕ} {r : ℝ} (C : PreparedCover N r) where
  n : ℕ
  three_le : 3 ≤ n
  vertex : Fin n → Fin C.m
  injective : Function.Injective vertex
  adjacent : ∀ i,VoronoiAdjacent C.center (vertex i) (vertex (finRotate n i))

namespace ActualRing
open Geometry.Basic (PreparedCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {N : ℕ} {r : ℝ} {C : PreparedCover N r} (E : ActualRing C)

def edge (i : Fin E.n) : ActualEdge C.center :=
  ⟨s(E.vertex i,E.vertex (finRotate E.n i)),by
    rw [SimpleGraph.mem_edgeSet]
    change voronoiDualGraph C.center _ _
    exact E.adjacent i⟩

theorem edge_injective : Function.Injective E.edge := by
  intro i j he
  have hp : s(E.vertex i,E.vertex (finRotate E.n i))=
      s(E.vertex j,E.vertex (finRotate E.n j)) := congrArg Subtype.val he
  rcases Sym2.eq_iff.mp hp with h | h
  · exact E.injective h.1
  · have hi : i=finRotate E.n j := E.injective h.1
    have hj : finRotate E.n i=j := E.injective h.2
    have htwice : finRotate E.n (finRotate E.n j)=j := by rwa [hi] at hj
    have hval := congrArg Fin.val htwice
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hval
    have hjlt := j.isLt
    have hn := E.three_le
    by_cases hlast : j.val+1=E.n
    · simp only [hlast,Nat.mod_self,zero_add,
        Nat.mod_eq_of_lt (show 1 < E.n by omega)] at hval
      omega
    · have hs : j.val+1 < E.n := by omega
      rw [Nat.mod_eq_of_lt hs] at hval
      by_cases hnext : j.val+1+1=E.n
      · rw [hnext,Nat.mod_self] at hval
        omega
      · rw [Nat.mod_eq_of_lt (show j.val+1+1 < E.n by omega)] at hval
        omega

def chain : ActualEdge C.center → ZMod 2 := fun e =>
  ∑ i : Fin E.n,if E.edge i=e then 1 else 0

theorem chain_apply (e : ActualEdge C.center) :
    E.chain e=if ∃ i,E.edge i=e then 1 else 0 := by
  classical
  by_cases he : ∃ i,E.edge i=e
  · obtain ⟨i,hi⟩ := he
    rw [ite_eq_left ⟨i,hi⟩,chain]
    have hs : (∑ j : Fin E.n,if E.edge j=e then (1 : ZMod 2) else 0)=
        (if E.edge i=e then 1 else 0) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        have hj : E.edge j ≠ e := fun hh => hji (E.edge_injective (hh.trans hi.symm))
        simp [hj]
      · simp
    simpa [hi] using hs
  · rw [ite_eq_right he,chain]
    apply Finset.sum_eq_zero
    intro i _
    have hi : E.edge i ≠ e := fun h => he ⟨i,h⟩
    simp [hi]

theorem chain_nonzero_iff (e : ActualEdge C.center) :
    E.chain e ≠ 0 ↔ ∃ i : Fin E.n,e.val=s(E.vertex i,E.vertex (finRotate E.n i)) := by
  classical
  rw [E.chain_apply]
  have hh : (∃ i,E.edge i=e) ↔
      ∃ i : Fin E.n,e.val=s(E.vertex i,E.vertex (finRotate E.n i)) := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,(congrArg Subtype.val hi).symm⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,Subtype.ext hi.symm⟩
  by_cases he : ∃ i,E.edge i=e
  · rw [ite_eq_left he]
    exact ⟨fun _ => hh.mp he, fun _ => one_ne_zero⟩
  · rw [ite_eq_right he]
    exact ⟨fun h => False.elim (h rfl), fun h => False.elim (he (hh.mpr h))⟩

theorem chain_closed :
    (incidence (@actualEdgeSrc C.m C.center)
      (@actualEdgeDst C.m C.center)).mulVecLin E.chain=0 := by
  classical
  funext v
  change (∑ e : ActualEdge C.center,
    incidence actualEdgeSrc actualEdgeDst v e *
      (∑ i : Fin E.n,if E.edge i=e then (1 : ZMod 2) else 0))=0
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsingle (i : Fin E.n) :
      (∑ e : ActualEdge C.center,
        incidence actualEdgeSrc actualEdgeDst v e*
          (if E.edge i=e then (1 : ZMod 2) else 0))=
        incidence actualEdgeSrc actualEdgeDst v (E.edge i) := by
    simp [eq_comm]
  simp_rw [hsingle]
  have hcolumn (i : Fin E.n) :
      incidence actualEdgeSrc actualEdgeDst v (E.edge i)=
        (if v=E.vertex i then (1 : ZMod 2) else 0)+
        (if v=E.vertex (finRotate E.n i) then 1 else 0) := by
    unfold incidence
    have hmem : (v = actualEdgeSrc (E.edge i) ∨ v = actualEdgeDst (E.edge i)) ↔
        (v = E.vertex i ∨ v = E.vertex (finRotate E.n i)) := by
      rw [actualEdge_mem]
      change v ∈ s(E.vertex i,E.vertex (finRotate E.n i)) ↔ _
      exact Sym2.mem_iff
    simp only [hmem]
    by_cases hv : v=E.vertex i
    · have hv' : v ≠ E.vertex (finRotate E.n i) := by
        rw [hv]
        exact (E.adjacent i).1
      simp only [ite_eq_left hv, ite_eq_left (Or.inl hv), ite_eq_right hv', add_zero]
    · by_cases hv' : v=E.vertex (finRotate E.n i)
      · simp only [ite_eq_right hv, ite_eq_left hv', ite_eq_left (Or.inr hv'), zero_add]
      · simp only [ite_eq_right hv, ite_eq_right hv', ite_eq_right (not_or.mpr ⟨hv,hv'⟩), zero_add]
  simp_rw [hcolumn]
  rw [Finset.sum_add_distrib]
  have hrotate :
      (∑ i : Fin E.n,if v=E.vertex (finRotate E.n i) then (1 : ZMod 2) else 0)=
      ∑ i : Fin E.n,if v=E.vertex i then (1 : ZMod 2) else 0 :=
    Equiv.sum_comp (finRotate E.n) (fun i => if v=E.vertex i then (1 : ZMod 2) else 0)
  rw [hrotate]
  have hadd (z : ZMod 2) : z+z=0 := by
    calc
      z+z=z+ -z := congrArg (z+·) (ZMod.neg_eq_self_mod_two z).symm
      _=0 := add_neg_cancel z
  exact hadd _

/-- A closed chain supported on a simple actual ring has one coefficient
on every ring edge.  The statement also permits edges outside the ring
away from its vertices; only the displayed local support condition is used. -/
theorem supported_chain_constant (z : ActualEdge C.center → ZMod 2)
    (hclosed : (incidence (@actualEdgeSrc C.m C.center)
      (@actualEdgeDst C.m C.center)).mulVecLin z=0)
    (hsupport : ∀ e : ActualEdge C.center,∀ i : Fin E.n,
      E.vertex i ∈ e.val → z e ≠ 0 → ∃ j : Fin E.n,E.edge j=e) :
    ∀ i j : Fin E.n,z (E.edge i)=z (E.edge j) := by
  classical
  have hprev (i : Fin E.n) :
      z (E.edge ((finRotate E.n).symm i))=z (E.edge i) := by
    let prev := (finRotate E.n).symm i
    have hnext : finRotate E.n prev=i := (finRotate E.n).apply_symm_apply i
    have hne : prev ≠ i := by
      intro he
      exact (E.adjacent prev).1 (by rw [hnext,he])
    have hedgeNe : E.edge prev ≠ E.edge i := E.edge_injective.ne hne
    let inc := incidence (@actualEdgeSrc C.m C.center) (@actualEdgeDst C.m C.center)
    have hinc₁ : inc (E.vertex i) (E.edge prev)=1 := by
      unfold inc incidence
      have hmem : E.vertex i ∈ (E.edge prev).val := by
        change E.vertex i ∈ s(E.vertex prev,E.vertex (finRotate E.n prev))
        simp [hnext]
      exact ite_eq_left ((actualEdge_mem _ _).mpr hmem)
    have hinc₂ : inc (E.vertex i) (E.edge i)=1 := by
      unfold inc incidence
      have hmem : E.vertex i ∈ (E.edge i).val := by
        change E.vertex i ∈ s(E.vertex i,E.vertex (finRotate E.n i))
        simp
      exact ite_eq_left ((actualEdge_mem _ _).mpr hmem)
    have hother (e : ActualEdge C.center)
        (hne₁ : e ≠ E.edge prev) (hne₂ : e ≠ E.edge i) :
        inc (E.vertex i) e*z e=0 := by
      by_cases hv : E.vertex i ∈ e.val
      · by_cases hz : z e=0
        · simp [hz]
        · obtain ⟨j,hj⟩ := hsupport e i hv hz
          rw [←hj] at hv
          change E.vertex i ∈ s(E.vertex j,E.vertex (finRotate E.n j)) at hv
          rcases Sym2.mem_iff.mp hv with hv | hv
          · have hij : i=j := E.injective hv
            exact False.elim (hne₂ (by simpa [hij] using hj.symm))
          · have hijn : i=finRotate E.n j := E.injective hv
            have hjprev : j=prev := by
              apply (finRotate E.n).injective
              exact hijn.symm.trans hnext.symm
            exact False.elim (hne₁ (by simpa [hjprev] using hj.symm))
      · have hi0 : inc (E.vertex i) e=0 := by
          unfold inc incidence
          exact ite_eq_right (fun he => hv ((actualEdge_mem _ _).mp he))
        simp [hi0]
    have hsum : (∑ e : ActualEdge C.center,inc (E.vertex i) e*z e)=
        z (E.edge prev)+z (E.edge i) := by
      calc
        _ = ∑ e ∈ ({E.edge prev,E.edge i} : Finset (ActualEdge C.center)),
            inc (E.vertex i) e*z e := by
          symm
          apply Finset.sum_subset (by intro e he; exact Finset.mem_univ e)
          intro e _ hnot
          apply hother e
          · intro he; exact hnot (by simp [he])
          · intro he; exact hnot (by simp [he])
        _ = _ := by simp [hedgeNe,hinc₁,hinc₂]
    have hzero := congrFun hclosed (E.vertex i)
    change (∑ e : ActualEdge C.center,inc (E.vertex i) e*z e)=0 at hzero
    rw [hsum] at hzero
    have hh := eq_neg_of_add_eq_zero_left hzero
    simpa only [ZMod.neg_eq_self_mod_two] using hh
  have hstep (i : Fin E.n) : z (E.edge (finRotate E.n i))=z (E.edge i) := by
    simpa only [Equiv.symm_apply_apply] using (hprev (finRotate E.n i)).symm
  have hiter (i : Fin E.n) : ∀ q : ℕ,
      z (E.edge ((finRotate E.n)^[q] i))=z (E.edge i) := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [Function.iterate_succ_apply',hstep,ih]
  let zero : Fin E.n := ⟨0,by have := E.three_le; omega⟩
  have hzero (i : Fin E.n) : (finRotate E.n)^[i.val] zero=i := by
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
    simp [zero,Nat.mod_eq_of_lt i.isLt]
  intro i j
  have hi := hiter zero i.val
  have hj := hiter zero j.val
  rw [hzero] at hi hj
  exact hi.trans hj.symm

/-- A nonempty closed subchain of a simple actual ring contains every
edge of that ring.  This is the algebraic outer-path coverage step. -/
theorem supported_chain_nonzero_everywhere (z : ActualEdge C.center → ZMod 2)
    (hclosed : (incidence (@actualEdgeSrc C.m C.center)
      (@actualEdgeDst C.m C.center)).mulVecLin z=0)
    (hsupport : ∀ e,z e ≠ 0 → ∃ j : Fin E.n,E.edge j=e)
    (hne : ∃ e,z e ≠ 0) : ∀ i,z (E.edge i) ≠ 0 := by
  obtain ⟨e,he⟩ := hne
  obtain ⟨j,hj⟩ := hsupport e he
  intro i
  rw [E.supported_chain_constant z hclosed (fun e _ _ he => hsupport e he) i j,hj]
  exact he

/-- Over F₂, the nonempty closed subchain is literally the full ring
chain, not merely a chain with the same support. -/
theorem supported_nonzero_chain_eq (z : ActualEdge C.center → ZMod 2)
    (hclosed : (incidence (@actualEdgeSrc C.m C.center)
      (@actualEdgeDst C.m C.center)).mulVecLin z=0)
    (hsupport : ∀ e,z e ≠ 0 → ∃ j : Fin E.n,E.edge j=e)
    (hne : ∃ e,z e ≠ 0) : z=E.chain := by
  classical
  have htwo : ∀ a : ZMod 2,a=0 ∨ a=1 := by decide
  funext e
  rw [E.chain_apply]
  by_cases he : ∃ i,E.edge i=e
  · rw [ite_eq_left he]
    obtain ⟨i,hi⟩ := he
    have hne' : z e ≠ 0 := by
      rw [←hi]
      exact E.supported_chain_nonzero_everywhere z hclosed hsupport hne i
    exact (htwo (z e)).resolve_left hne'
  · rw [ite_eq_right he]
    by_contra hn
    exact he (hsupport e hn)

def coeff : ActualFace C.center → ZMod 2 :=
  Classical.choose (actual_cycle_existsUnique_filling C E.chain E.chain_closed)

theorem coeff_boundary : (∑ f,E.coeff f • actualEdgeFaceBoundary f)=E.chain :=
  (Classical.choose_spec (actual_cycle_existsUnique_filling C E.chain E.chain_closed)).1

def filling : Finset (ActualFace C.center) := selectedFilling E.coeff

theorem boundary_apply (e : ActualEdge C.center) :
    (∑ f ∈ E.filling,actualEdgeFaceBoundary f e)=E.chain e := by
  have h := (selectedFilling_boundary E.coeff).trans E.coeff_boundary
  simpa only [filling,Finset.sum_apply] using congrFun h e

theorem oriented_boundary :
    actualDirectedBoundary E.filling=
      Finset.univ.image (fun i : Fin E.n => (E.vertex i,E.vertex (finRotate E.n i))) ∨
    actualDirectedBoundary E.filling=
      Finset.univ.image (fun i : Fin E.n => (E.vertex (finRotate E.n i),E.vertex i)) := by
  apply actualSide_mod_ring_is_directed_ring C.general_position.injective
    C.general_position.no_three C.general_position.no_four
    C.general_position.no_boundary_three E.filling E.three_le E.vertex E.injective E.adjacent
  intro e
  rw [E.boundary_apply]
  exact E.chain_nonzero_iff e

theorem chain_zero_off_ring (v : Fin C.m) (hv : ∀ i,E.vertex i ≠ v)
    (e : ActualEdge C.center) (he : v ∈ e.val) : E.chain e=0 := by
  by_contra hn
  obtain ⟨i,hi⟩ := (E.chain_nonzero_iff e).1 hn
  rw [hi,Sym2.mem_iff] at he
  rcases he with he | he
  · exact hv i he.symm
  · exact hv (finRotate E.n i) he.symm

/-- An original outer owner omitted by a ring has coefficient zero on
every incident actual face. This holds even when other ring labels are outer. -/
theorem outer_face_zero {R : ℝ} (D : Data R) (hRU : R ≤ radiusUpper)
    (E : ActualRing D.prepared.toPreparedCover) (v : Fin D.prepared.m)
    (hv : v ∈ unitBoundaryCells D.prepared.center) (hoff : ∀ i,E.vertex i ≠ v)
    (f : ActualFace D.prepared.center) (hvf : v ∈ f.val) : E.coeff f=0 := by
  let M := D.boundaryModel hRU
  obtain ⟨i,hi⟩ := (D.cycle.owner_range v).1 hv
  let a₀ := D.cycle.owner (D.cycle.next i)
  have hva₀ : v ≠ a₀ := by
    rw [← hi]
    exact D.cycle.neighbor_labels_ne (by have := D.owners_lower; omega) i
  obtain ⟨g,hg,hunique⟩ := M.actualLink_boundary_face_unique
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three i
  have hg' : s(v,a₀) ∈ g.linkTriangle.edges := by
    simpa only [M,DiskCovering.N20.Lower.Classification.Data.boundaryModel,hi,a₀] using hg
  obtain ⟨_,hvg,hag⟩ := (g.linkTriangle_edge v a₀).1 hg'
  apply filling_zero_at_site_of_link D.prepared.toPreparedCover E.coeff E.chain
    E.coeff_boundary v a₀ hva₀ (E.chain_zero_off_ring v hoff)
    (M.actualLink_connected D.prepared.general_position.no_three
      D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three v)
    g hvg hag ?_ f hvf
  intro h hvh hah
  apply hunique h
  have he := (h.linkTriangle_edge v a₀).2 ⟨hva₀,hvh,hah⟩
  simpa only [M,DiskCovering.N20.Lower.Classification.Data.boundaryModel,hi,a₀] using he

end ActualRing
end
end DiskCovering.N20.Lower.Classification.SupportedCycle
