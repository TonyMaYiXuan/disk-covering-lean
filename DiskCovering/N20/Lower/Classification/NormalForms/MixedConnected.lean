module

public import DiskCovering.N20.Lower.Classification.NormalForms.MixedChain

@[expose] public section

/-! All actual mixed faces belong to one component.  A component label is
extended by zero on the III and BBB faces.  BI boundary vanishes; the only
remaining inner boundary is the supported simple ring and has one constant
coefficient.  Subtracting that coefficient and using actual site-link
connectivity forces the same label on every mixed face. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N20.Lower.Classification.SupportedCycle Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} {D : Data R} (E : GuardedCycle D)

theorem ring_chain_constant (chain : ActualEdge D.prepared.center → ZMod 2)
    (hclosed : (incidence (@actualEdgeSrc D.prepared.m D.prepared.center)
      (@actualEdgeDst D.prepared.m D.prepared.center)).mulVecLin chain=0)
    (hsupport : ∀ edge : ActualEdge D.prepared.center,∀ i : Fin E.k,
      E.vertex i ∈ edge.val → chain edge ≠ 0 → ∃ j : Fin E.k,E.chainEdge j=edge) :
    ∀ i j : Fin E.k,chain (E.chainEdge i)=chain (E.chainEdge j) := by
  have hprev (i : Fin E.k) :
      chain (E.chainEdge (E.next.symm i))=chain (E.chainEdge i) := by
    let prev := E.next.symm i
    have hnext : E.next prev=i := E.next.apply_symm_apply i
    have hne : prev ≠ i := by
      intro he
      have hn := E.step_ne prev
      apply hn
      rw [hnext,he]
    have hedgeNe : E.chainEdge prev ≠ E.chainEdge i := E.chainEdge_injective.ne hne
    let inc := incidence (@actualEdgeSrc D.prepared.m D.prepared.center)
      (@actualEdgeDst D.prepared.m D.prepared.center)
    have hinc₁ : inc (E.vertex i) (E.chainEdge prev)=1 := by
      have hm : E.vertex i ∈ (E.chainEdge prev).val := by
        change E.vertex i ∈ s(E.vertex prev,E.vertex (E.next prev))
        simp [hnext]
      exact ite_eq_left ((actualEdge_mem _ _).mpr hm)
    have hinc₂ : inc (E.vertex i) (E.chainEdge i)=1 := by
      have hm : E.vertex i ∈ (E.chainEdge i).val := by
        change E.vertex i ∈ s(E.vertex i,E.vertex (E.next i))
        simp
      exact ite_eq_left ((actualEdge_mem _ _).mpr hm)
    have hother (edge : ActualEdge D.prepared.center)
        (hne₁ : edge ≠ E.chainEdge prev) (hne₂ : edge ≠ E.chainEdge i) :
        inc (E.vertex i) edge*chain edge=0 := by
      by_cases hv : E.vertex i ∈ edge.val
      · by_cases hc : chain edge=0
        · simp [hc]
        · obtain ⟨j,hj⟩ := hsupport edge i hv hc
          rw [←hj] at hv
          change E.vertex i ∈ s(E.vertex j,E.vertex (E.next j)) at hv
          rcases Sym2.mem_iff.mp hv with hv | hv
          · have hij : i=j := E.cycle.vertex_injective hv
            exact False.elim (hne₂ (by simpa [hij] using hj.symm))
          · have hijn : i=E.next j := E.cycle.vertex_injective hv
            have hjprev : j=prev := by
              apply E.next.injective
              exact hijn.symm.trans hnext.symm
            exact False.elim (hne₁ (by simpa [hjprev] using hj.symm))
      · have hi0 : inc (E.vertex i) edge=0 := by
          exact ite_eq_right (fun h => hv ((actualEdge_mem _ _).mp h))
        simp [hi0]
    have hsum : (∑ edge : ActualEdge D.prepared.center,
        inc (E.vertex i) edge*chain edge)=
        chain (E.chainEdge prev)+chain (E.chainEdge i) := by
      calc
        _ = ∑ edge ∈ ({E.chainEdge prev,E.chainEdge i} : Finset (ActualEdge D.prepared.center)),
            inc (E.vertex i) edge*chain edge := by
          symm
          apply Finset.sum_subset (by intro e he; exact Finset.mem_univ e)
          intro edge _ hnot
          apply hother edge
          · intro he; exact hnot (by simp [he])
          · intro he; exact hnot (by simp [he])
        _ = _ := by simp [hedgeNe,hinc₁,hinc₂]
    have hzero := congrFun hclosed (E.vertex i)
    change (∑ edge : ActualEdge D.prepared.center,
      inc (E.vertex i) edge*chain edge)=0 at hzero
    rw [hsum] at hzero
    have hh := eq_neg_of_add_eq_zero_left hzero
    simpa only [ZMod.neg_eq_self_mod_two] using hh
  have hstep (i : Fin E.k) : chain (E.chainEdge (E.next i))=chain (E.chainEdge i) := by
    simpa only [Equiv.symm_apply_apply] using (hprev (E.next i)).symm
  have hiter (i : Fin E.k) : ∀ q : ℕ,
      chain (E.chainEdge (E.next^[q] i))=chain (E.chainEdge i) := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Function.iterate_succ_apply',hstep,ih]
  let zero : Fin E.k := ⟨0,by have := E.k_lower; omega⟩
  have hzero (i : Fin E.k) : E.next^[i.val] zero=i := by
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
    simp [zero,Nat.mod_eq_of_lt i.isLt]
  intro i j
  have hi := hiter zero i.val
  have hj := hiter zero j.val
  rw [hzero] at hi hj
  exact hi.trans hj.symm

theorem guard_labels_constant (hRU : R ≤ radiusUpper)
    (hcomplete : ∀ f : ActualFace D.prepared.center,
      (∀ v ∈ f.val,v ∉ unitBoundaryCells D.prepared.center) → f ∈ E.filling)
    (label : Face D.prepared.center → ZMod 2)
    (hlabel : ∀ f g,(graph D.prepared.center).Adj f g → label f=label g) :
    ∀ i j : Fin E.k,label (guardFace E i)=label (guardFace E j) := by
  have hs : ∀ edge : ActualEdge D.prepared.center,∀ i : Fin E.k,
      E.vertex i ∈ edge.val → boundary (coefficient label) edge ≠ 0 →
        ∃ j : Fin E.k,E.chainEdge j=edge := by
    intro edge i hv hn
    by_contra hnot
    exact hn (boundary_inner_off_ring_zero E hRU hcomplete label hlabel edge
      (E.vertex i) hv (mem_interiorSites.mp (E.vertex_inner i)) hnot)
  have h := ring_chain_constant E (boundary (coefficient label))
    (boundary_closed D.prepared.toPreparedCover (coefficient label)) hs
  intro i j
  simpa only [boundary_on_ring E hRU] using h i j

/-- A BI-constant label is constant on the entire actual mixed face set. -/
theorem actual_labels_constant (hRU : R ≤ radiusUpper)
    (hcomplete : ∀ f : ActualFace D.prepared.center,
      (∀ v ∈ f.val,v ∉ unitBoundaryCells D.prepared.center) → f ∈ E.filling)
    (label : Face D.prepared.center → ZMod 2)
    (hlabel : ∀ f g,(graph D.prepared.center).Adj f g → label f=label g) :
    ∀ f g,label f=label g := by
  let zero : Fin E.k := ⟨0,by have := E.k_lower; omega⟩
  let scalar := label (guardFace E zero)
  let shifted : Face D.prepared.center → ZMod 2 := fun f => label f-scalar
  have hshift : ∀ f g,(graph D.prepared.center).Adj f g → shifted f=shifted g := by
    intro f g hfg
    simp only [shifted,hlabel f g hfg]
  have hguards : ∀ i : Fin E.k,shifted (guardFace E i)=0 := by
    intro i
    have h := guard_labels_constant E hRU hcomplete label hlabel i zero
    simp [shifted,scalar,h]
  have hinnerzero : ∀ edge : ActualEdge D.prepared.center,∀ v : Fin D.prepared.m,
      v ∈ edge.val → v ∉ unitBoundaryCells D.prepared.center →
        boundary (coefficient shifted) edge=0 := by
    intro edge v hv hi
    by_cases hring : ∃ i : Fin E.k,E.chainEdge i=edge
    · obtain ⟨i,rfl⟩ := hring
      rw [boundary_on_ring E hRU]
      exact hguards i
    · exact boundary_inner_off_ring_zero E hRU hcomplete shifted hshift edge v hv hi hring
  have hzero (f : Face D.prepared.center) : shifted f=0 := by
    obtain ⟨v,hvf,hvi⟩ := f.property.2
    obtain ⟨a,haf,hao⟩ := f.property.1
    have hav : a ≠ v := by intro h; subst a; exact hvi hao
    have hvS : v ∈ E.fillingVertices := by
      rw [E.fillingVertices_eq_inner hRU]
      exact mem_interiorSites.mpr hvi
    obtain ⟨g,hg,hvg⟩ := E.mem_fillingVertices.mp hvS
    obtain ⟨b,hbg,hbv⟩ : ∃ b,b ∈ g.val ∧ b ≠ v := by
      obtain ⟨b,hb,c,hc,hbc⟩ := Finset.one_lt_card.mp (by rw [g.card]; decide)
      by_cases hbv : b=v
      · exact ⟨c,hc,by intro hcv; exact hbc (hbv.trans hcv.symm)⟩
      · exact ⟨b,hb,hbv⟩
    have hadjA : (Geometry.UnitDiskVoronoi.actualLinkSkeleton D.prepared.center).Adj v a :=
      ⟨hav.symm,f.val.witness,
        f.val.witness_mem D.prepared.general_position.no_three v hvf,
        f.val.witness_mem D.prepared.general_position.no_three a haf⟩
    have hadjB : (Geometry.UnitDiskVoronoi.actualLinkSkeleton D.prepared.center).Adj v b :=
      ⟨hbv.symm,g.witness,
        g.witness_mem D.prepared.general_position.no_three v hvg,
        g.witness_mem D.prepared.general_position.no_three b hbg⟩
    have hlink := (D.boundaryModel hRU).neighbor_link_connected v a b hadjA hadjB
    have heq := filling_coeff_eq_along_link D.prepared.toPreparedCover
      (coefficient shifted) (boundary (coefficient shifted)) rfl v
      (fun edge hve => hinnerzero edge v hve hvi) hlink f.val g hav hbv hvf haf hvg hbg
    rw [coefficient_inner_zero shifted g (E.filling_all_inner hRU hg)] at heq
    simpa only [coefficient,dite_eq_left f.property] using heq
  intro f g
  have hf := sub_eq_zero.mp (hzero f)
  have hg := sub_eq_zero.mp (hzero g)
  exact hf.trans hg.symm

/-- The one mixed annulus cycle is a theorem about the entire actual face
set; it is not included as a field of a cap/fan presentation. -/
theorem actual_connected (hRU : R ≤ radiusUpper)
    (hcomplete : ∀ f : ActualFace D.prepared.center,
      (∀ v ∈ f.val,v ∉ unitBoundaryCells D.prepared.center) → f ∈ E.filling) :
    (graph D.prepared.center).Connected := by
  let zero : Fin E.k := ⟨0,by have := E.k_lower; omega⟩
  let root := guardFace E zero
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨root,?_⟩
  intro target
  by_contra htarget
  let label : Face D.prepared.center → ZMod 2 :=
    fun f => if (graph D.prepared.center).Reachable root f then 0 else 1
  have hlabel : ∀ f g,(graph D.prepared.center).Adj f g → label f=label g := by
    intro f g hfg
    by_cases hf : (graph D.prepared.center).Reachable root f
    · have hg := hf.trans hfg.reachable
      simp [label,hf,hg]
    · have hg : ¬ (graph D.prepared.center).Reachable root g := by
        intro hh
        exact hf (hh.trans hfg.symm.reachable)
      simp [label,hf,hg]
  have heq := actual_labels_constant E hRU hcomplete label hlabel root target
  simp [label,htarget] at heq

theorem all_mixed_faces_form_one_cycle (hRU : R ≤ radiusUpper)
    (hcomplete : ∀ f : ActualFace D.prepared.center,
      (∀ v ∈ f.val,v ∉ unitBoundaryCells D.prepared.center) → f ∈ E.filling) :
    ∃ xs : List (Face D.prepared.center), xs.Nodup ∧ 3 ≤ xs.length ∧
      (∀ f, f ∈ xs) ∧
      ∀ f g,(graph D.prepared.center).Adj f g ↔
        s(f,g) ∈ (Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map (fun fg => s(fg.1,fg.2)) :=
  actual_ordered_cycle (D.boundaryModel hRU) (actual_connected E hRU hcomplete)

theorem actual_iii_complete (hRU : R ≤ radiusUpper)
    (f : ActualFace D.prepared.center)
    (hf : ∀ v ∈ f.val,v ∉ unitBoundaryCells D.prepared.center) : f ∈ E.filling := by
  rw [E.filling_eq_innerFaces hRU]
  exact mem_innerFaces.mpr (fun v hv => mem_interiorSites.mpr (hf v hv))

include E in
/-- No extra topological premise remains in this actual mixed-cycle exit. -/
theorem actual_mixed_connected (hRU : R ≤ radiusUpper) :
    (graph D.prepared.center).Connected :=
  actual_connected E hRU (actual_iii_complete E hRU)

include E in
theorem actual_mixed_cycle (hRU : R ≤ radiusUpper) :
    ∃ xs : List (Face D.prepared.center), xs.Nodup ∧ 3 ≤ xs.length ∧
      (∀ f, f ∈ xs) ∧
      ∀ f g,(graph D.prepared.center).Adj f g ↔
        s(f,g) ∈ (Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map (fun fg => s(fg.1,fg.2)) :=
  all_mixed_faces_form_one_cycle E hRU (actual_iii_complete E hRU)

end
end DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces
