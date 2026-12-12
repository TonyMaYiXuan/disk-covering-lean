module

public import DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix
public import DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation
public import DiskCovering.N20.Lower.Classification.NormalForms.ModelNecessity
public import DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels

@[expose] public section

/-! The actual outer-owner positions are the cumulative original cap
spans.  The proof follows the same complete mixed word from its actual
cut; it does not assign fresh outer positions to a formal model. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.FanPositions

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle DiskCovering.N20.Lower.Classification.NormalForms.FanAssembly DiskCovering.N20.Lower.Classification.NormalForms.CappedWord DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} {D : DiskCovering.N20.Lower.Classification.Data R} {W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D)}
  {E : GuardedCycle D} {hRU : R ≤ radiusUpper}
  (N : DiskCovering.N20.Lower.Classification.NormalForms.FanAssembly.Normalization W E hRU)

def outerStart : Fin D.cycle.count := W.outerIndex N.data.start

def outerValue (i : Fin W.count) : ℕ :=
  (E.cycleOwners (outerStart N) (W.outerIndex (N.data.index i))).val

theorem owners_iterate (q : ℕ) (i : Fin D.cycle.count) :
    E.cycleOwners (outerStart N) ((finRotate D.cycle.count)^[q] i)=
      (finRotate D.cycle.count)^[q] (E.cycleOwners (outerStart N) i) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply',E.cycleOwners_next,ih,
      Function.iterate_succ_apply']

/-- One literal original BBI changes the owner by its whole short-cap
span; a BII changes no outer owner. -/
theorem owner_step (hForward : Forward W E hRU) (i : Fin W.count) :
    (E.cycleOwners (outerStart N) (W.outerIndex i)).val=
      ((E.cycleOwners (outerStart N) (W.outerIndex (W.next.symm i))).val+
        if OuterStep W i then (W.capAt hRU E i).removed+1 else 0)%D.cycle.count := by
  by_cases hi : OuterStep W i
  · let s := DiskCovering.N20.Lower.Classification.NormalForms.ActualCaps.shortRoot E hRU (W.bbiAt i hi)
    have hf := hForward i hi
    have he : W.outerIndex i=(finRotate D.cycle.count)^[s.span]
        (W.outerIndex (W.next.symm i)) := by
      rw [←hf.1,←hf.2,DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation.iterate_arcIndex,s.arc_finish]
    rw [ite_eq_left hi,W.capAt_span hRU E i hi,he,owners_iterate,finRotate_iterate_val]
  · have he : W.outerIndex (W.next.symm i)=W.outerIndex i := by
      apply D.cycle.owner_injective
      rw [W.outerIndex_owner,W.outerIndex_owner]
      exact not_not.mp hi
    rw [ite_eq_right hi,he,Nat.add_zero]
    exact (Nat.mod_eq_of_lt (E.cycleOwners (outerStart N) (W.outerIndex i)).isLt).symm

theorem ordered_step (hForward : Forward W E hRU) (i : Fin W.count) :
    outerValue N i=(outerValue N ((finRotate W.count).symm i)+DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix.stepWeight N i)%
      D.cycle.count := by
  have h := owner_step N hForward (N.data.index i)
  simpa only [outerValue,DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix.stepWeight,N.data.previous_ordered] using h

theorem start_not_outerStep : ¬ OuterStep W N.data.start := by
  let zero : Fin E.k := ⟨0,by have := E.k_lower; omega⟩
  have hfirst : DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.first N.data.ordered N.data.ordered_monotone
      N.data.ordered_surjective zero=⟨0,by have := W.lower; omega⟩ := by
    apply Fin.ext
    rw [DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.first_val]
    exact (orderedWordPrefix_ends N.data.ordered).1
  have he : N.guardPosition zero=N.data.start := by
    unfold FanAssembly.Normalization.guardPosition
    rw [hfirst]
    rfl
  rw [←he]
  exact N.guardPosition_not_outerStep zero

theorem stepWeight_zero (hq : 0 < W.count) : DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix.stepWeight N ⟨0,hq⟩=0 := by
  unfold DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix.stepWeight
  exact ite_eq_right (start_not_outerStep N)

theorem outerValue_zero (hq : 0 < W.count) : outerValue N ⟨0,hq⟩=0 := by
  change (E.cycleOwners (outerStart N) (outerStart N)).val=0
  exact SupportedCycle.CycleLabels.cutEquiv_start (outerStart N)

/-- Induction through the actual cyclic face word, starting immediately
after the unique last-to-first inner step. -/
theorem outgoing_value (hForward : Forward W E hRU) (i : Fin W.count) :
    outerValue N i=DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix.prefixWeight N (i.val+1)%D.cycle.count := by
  have hall (q : ℕ) : ∀ hq : q < W.count,
      outerValue N ⟨q,hq⟩=DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix.prefixWeight N (q+1)%D.cycle.count := by
    induction q with
    | zero =>
      intro hq
      rw [outerValue_zero,DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix.prefix_succ N 0 hq,DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix.prefix_zero,stepWeight_zero]
      simp
    | succ q ih =>
      intro hq
      have hql : q < W.count := by omega
      let current : Fin W.count := ⟨q+1,hq⟩
      have hp : (finRotate W.count).symm current=⟨q,hql⟩ := by
        rw [DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.previous_of_pos current (by change 0<q+1; omega)]
        apply Fin.ext
        change q+1-1=q
        omega
      have hs := ordered_step N hForward current
      rw [hp,ih hql] at hs
      change outerValue N current=DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix.prefixWeight N ((q+1)+1)%D.cycle.count
      rw [DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix.prefix_succ N (q+1) hq]
      simpa only [Nat.mod_add_mod] using hs
  exact hall i.val i.isLt

/-- The incoming owner is the cumulative sum before, rather than after,
the face at the selected original word position. -/
theorem incoming_value (hForward : Forward W E hRU) (i : Fin W.count) :
    (E.cycleOwners (outerStart N) (W.outerIndex (W.next.symm (N.data.index i)))).val=
      DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix.prefixWeight N i.val%D.cycle.count := by
  by_cases hi : i.val=0
  · have hi' : i=⟨0,by have := W.lower; omega⟩ := Fin.ext hi
    rw [hi']
    have hn : ¬OuterStep W (N.data.index ⟨0,by have := W.lower; omega⟩) :=
      start_not_outerStep N
    have he : W.outerIndex (W.next.symm (N.data.index ⟨0,by have := W.lower; omega⟩))=
        W.outerIndex (N.data.index ⟨0,by have := W.lower; omega⟩) := by
      apply D.cycle.owner_injective
      rw [W.outerIndex_owner,W.outerIndex_owner]
      exact not_not.mp hn
    rw [he,DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix.prefix_zero,Nat.zero_mod]
    exact outerValue_zero N (by have := W.lower; omega)
  · rw [←N.data.previous_ordered]
    change outerValue N ((finRotate W.count).symm i)=_
    rw [outgoing_value N hForward]
    have hp : ((finRotate W.count).symm i).val+1=i.val := by
      rw [DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.previous_of_pos i (by omega)]
      change i.val-1+1=i.val
      omega
    rw [hp]

theorem guard_position_value (hForward : Forward W E hRU) (j : Fin E.k) :
    (E.cycleOwners (outerStart N) (W.outerIndex (N.guardPosition j))).val=
      rowStart N.fans j.val%D.cycle.count := by
  let i := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.first N.data.ordered N.data.ordered_monotone N.data.ordered_surjective j
  have h := outgoing_value N hForward i
  rw [DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix.prefix_guard_after N j] at h
  exact h

theorem cap_position_start (hForward : Forward W E hRU)
    (j : Fin E.k) (t : Fin (N.capCount j)) :
    (E.cycleOwners (outerStart N) (W.outerIndex (W.next.symm (N.capPosition j t)))).val=
      (rowStart N.fans j.val+capStart (N.fan j) t.val)%D.cycle.count := by
  let i := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex N.data.ordered N.data.ordered_monotone N.data.ordered_surjective j t
  have h := incoming_value N hForward i
  rw [DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix.prefix_cap N j t] at h
  exact h

theorem cap_position_finish (hForward : Forward W E hRU)
    (j : Fin E.k) (t : Fin (N.capCount j)) :
    (E.cycleOwners (outerStart N) (W.outerIndex (N.capPosition j t))).val=
      (rowStart N.fans j.val+capStart (N.fan j) t.val+
        (W.capAt hRU E (N.capPosition j t)).removed+1)%D.cycle.count := by
  let i := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex N.data.ordered N.data.ordered_monotone N.data.ordered_surjective j t
  have h := outgoing_value N hForward i
  rw [DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix.prefix_cap_after N j t] at h
  change outerValue N i=_
  exact h

/-- Each original BII guard is the actual outer owner at a run boundary;
normalizing the outer cut is a bijection and preserves their cardinality. -/
theorem usedOwners_le_guards (hForward : Forward W E hRU) :
    E.usedOwners.card ≤ guards N.fans := by
  classical
  let g : Fin E.k → Fin D.cycle.count :=
    fun q => E.cycleOwners (outerStart N) (E.guard q)
  have hguard (q : Fin E.k) : (g q).val ∈ DiskCovering.N20.Lower.Classification.NormalForms.ModelNecessity.guardValues D.cycle.count N.fans := by
    obtain ⟨j,hj⟩ := N.original_guard_is_run_guard q
    have hm := (W.endpoint_members (N.guardPosition j)).2.2.1
    have he : W.outer (N.guardPosition j)=D.cycle.owner (E.guard q) :=
      MixedWord.Order.guard_outer_member E q _ (hj ▸ hm)
        (W.endpoints (N.guardPosition j)).2.1
    have hi : W.outerIndex (N.guardPosition j)=E.guard q := by
      apply D.cycle.owner_injective
      rw [W.outerIndex_owner]
      exact he
    have hp := guard_position_value N hForward j
    rw [hi] at hp
    change (E.cycleOwners (outerStart N) (E.guard q)).val ∈ _
    rw [hp]
    exact Finset.mem_image.mpr
      ⟨Fin.cast N.fans_length.symm j,Finset.mem_univ _,rfl⟩
  have h := DiskCovering.N20.Lower.Classification.NormalForms.ModelNecessity.guard_image_card_le D.cycle.count
    (by have := D.owners_lower; omega) N.fans N.fullCycle g hguard
  have hc : (Finset.univ.image g).card=E.usedOwners.card := by
    have he : Finset.univ.image g=E.usedOwners.image (E.cycleOwners (outerStart N)) := by
      simp only [SupportedCycle.GuardedCycle.usedOwners,Finset.image_image,g,Function.comp_def]
    rw [he,Finset.card_image_of_injective _ (E.cycleOwners (outerStart N)).injective]
  rwa [hc] at h

end
end DiskCovering.N20.Lower.Classification.NormalForms.FanPositions
