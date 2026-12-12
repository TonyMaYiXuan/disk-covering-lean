module

public import DiskCovering.N20.Lower.Classification.NormalForms.CappedWord
public import DiskCovering.N20.Lower.Classification.NormalForms.ReversedOrder
public import DiskCovering.N20.Lower.Classification.NormalForms.RingPaths

@[expose] public section

/-! Coherent orientation of every original short outer cap in the actual
mixed word. Integer path boundaries telescope along that same word.
Original face incidence gives pairwise disjoint paths, hence their signs
are all equal. A literal reversal of the actual face order then gives a
forward word; centers, faces and cap diagonals are unchanged. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle DiskCovering.N20.Lower.Classification.NormalForms.ActualCaps DiskCovering.N20.Lower.Classification.NormalForms.CappedWord
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} {D : DiskCovering.N20.Lower.Classification.Data R}

theorem iterate_arcIndex (p : Fin D.cycle.count) (t : ℕ) :
    (finRotate D.cycle.count)^[t] p=arcIndex p t := by
  apply Fin.ext
  rw [finRotate_iterate_val]
  rfl

theorem record_path_mem (E : GuardedCycle D) (hRU : R ≤ radiusUpper)
    (f : BBIFace D) (i : Fin D.cycle.count) :
    i ∈ DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.shortPath (shortRoot E hRU f).start (shortRoot E hRU f).span ↔
      i.val ∈ (record E hRU f).steps := by
  rw [mem_record_steps]
  constructor
  · intro hi
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hi
    exact ⟨⟨t,Finset.mem_range.mp ht⟩,(iterate_arcIndex _ t).symm.trans he⟩
  · rintro ⟨t,ht⟩
    exact Finset.mem_image.mpr ⟨t.val,Finset.mem_range.mpr t.isLt,
      (iterate_arcIndex _ t.val).trans ht⟩

def Forward (W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D)) (E : GuardedCycle D) (hRU : R ≤ radiusUpper) : Prop :=
  ∀ i : Fin W.count,∀ hi : OuterStep W i,
    (shortRoot E hRU (W.bbiAt i hi)).start=W.outerIndex (W.next.symm i) ∧
      (shortRoot E hRU (W.bbiAt i hi)).finish=W.outerIndex i

def Backward (W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D)) (E : GuardedCycle D) (hRU : R ≤ radiusUpper) : Prop :=
  ∀ i : Fin W.count,∀ hi : OuterStep W i,
    (shortRoot E hRU (W.bbiAt i hi)).start=W.outerIndex i ∧
      (shortRoot E hRU (W.bbiAt i hi)).finish=W.outerIndex (W.next.symm i)

namespace Word

variable (W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D)) (E : GuardedCycle D) (hRU : R ≤ radiusUpper)

def paths (i : Fin W.count) : Finset (Fin D.cycle.count) :=
  if hi : OuterStep W i then
    DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.shortPath (shortRoot E hRU (W.bbiAt i hi)).start
      (shortRoot E hRU (W.bbiAt i hi)).span else ∅

def sign (i : Fin W.count) : ℤ :=
  if hi : OuterStep W i then
    if (shortRoot E hRU (W.bbiAt i hi)).start=W.outerIndex (W.next.symm i) then 1 else -1
  else 0

theorem path_nonempty (i : Fin W.count) (hi : OuterStep W i) : (paths W E hRU i).Nonempty := by
  rw [paths,dite_eq_left hi]
  exact DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.shortPath_nonempty _ (shortRoot E hRU (W.bbiAt i hi)).span_pos

theorem path_nonempty_iff (i : Fin W.count) :
    (paths W E hRU i).Nonempty ↔ OuterStep W i := by
  constructor
  · intro h
    by_contra hi
    simp only [paths,dite_eq_right hi,Finset.not_nonempty_empty] at h
  · exact path_nonempty W E hRU i

theorem paths_disjoint : Pairwise (fun i j : Fin W.count =>
    Disjoint (paths W E hRU i) (paths W E hRU j)) := by
  intro i j hij
  by_cases hi : OuterStep W i
  · by_cases hj : OuterStep W j
    · rw [paths,dite_eq_left hi,paths,dite_eq_left hj]
      have hne : W.bbiAt i hi≠W.bbiAt j hj := by
        intro he
        apply hij
        apply W.face.injective
        apply Subtype.ext
        exact congrArg (fun f : BBIFace D => f.val) he
      apply Finset.disjoint_left.mpr
      intro v hv hw
      exact Finset.disjoint_left.mp (record_steps_disjoint E hRU hne)
        ((record_path_mem E hRU (W.bbiAt i hi) v).1 hv)
        ((record_path_mem E hRU (W.bbiAt j hj) v).1 hw)
    · simp [paths,hj]
  · simp [paths,hi]

theorem endpoints_ne (i : Fin W.count) (hi : OuterStep W i) :
    W.outerIndex (W.next.symm i)≠W.outerIndex i := by
  intro he
  apply hi
  rw [←W.outerIndex_owner (W.next.symm i),←W.outerIndex_owner i,he]

theorem boundary (i : Fin W.count) (v : Fin D.cycle.count) :
    sign W E hRU i*(DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.indicator (paths W E hRU i) v-
      DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.indicator (paths W E hRU i) ((finRotate D.cycle.count).symm v))=
      (if W.outerIndex (W.next.symm i)=v then (1 : ℤ) else 0)-
        (if W.outerIndex i=v then 1 else 0) := by
  by_cases hi : OuterStep W i
  · let s := shortRoot E hRU (W.bbiAt i hi)
    have he : (finRotate D.cycle.count)^[s.span] s.start=s.finish :=
      (iterate_arcIndex s.start s.span).trans s.arc_finish
    rcases W.bbiAt_endpoints hRU E i hi with hf | hb
    · have hp := DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.shortPath_forward ⟨D.owners_lower,D.owners_upper⟩
        s.start s.finish v s.span s.span_le_three he
      change s.start=W.outerIndex (W.next.symm i) ∧ s.finish=W.outerIndex i at hf
      simp only [paths,sign,dite_eq_left hi]
      change (if s.start=W.outerIndex (W.next.symm i) then (1:ℤ) else -1) *
        (DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.indicator (DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.shortPath s.start s.span) v-
          DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.indicator (DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.shortPath s.start s.span) ((finRotate D.cycle.count).symm v))=_
      rw [ite_eq_left hf.1,←hf.1,←hf.2]
      exact hp
    · have hn : s.start≠W.outerIndex (W.next.symm i) := by
        rw [hb.1]
        exact (endpoints_ne W i hi).symm
      have hp := DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.shortPath_reverse ⟨D.owners_lower,D.owners_upper⟩
        s.start s.finish v s.span s.span_le_three he
      change s.start=W.outerIndex i ∧ s.finish=W.outerIndex (W.next.symm i) at hb
      simp only [paths,sign,dite_eq_left hi]
      change (if s.start=W.outerIndex (W.next.symm i) then (1:ℤ) else -1) *
        (DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.indicator (DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.shortPath s.start s.span) v-
          DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.indicator (DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.shortPath s.start s.span) ((finRotate D.cycle.count).symm v))=_
      rw [ite_eq_right hn,←hb.1,←hb.2]
      exact hp
  · have he : W.outerIndex (W.next.symm i)=W.outerIndex i := by
      apply D.cycle.owner_injective
      rw [W.outerIndex_owner,W.outerIndex_owner]
      exact not_not.mp hi
    rw [paths,dite_eq_right hi,sign,dite_eq_right hi,he]
    simp

theorem nonempty_path : ∃ i : Fin W.count,(paths W E hRU i).Nonempty := by
  obtain ⟨f,hf⟩ := W.exists_bbi E hRU
  let g : BBIFace D := ⟨f,hf⟩
  obtain ⟨i,hi⟩ := (W.bbiEquiv hRU).surjective g
  exact ⟨i.val,path_nonempty W E hRU i.val i.property⟩

theorem sign_cases (i : Fin W.count) (hi : (paths W E hRU i).Nonempty) :
    sign W E hRU i=1 ∨ sign W E hRU i= -1 := by
  have hp := (path_nonempty_iff W E hRU i).1 hi
  rw [sign,dite_eq_left hp]
  split_ifs <;> simp

theorem signs :
    (∀ i,(paths W E hRU i).Nonempty → sign W E hRU i=1) ∨
      (∀ i,(paths W E hRU i).Nonempty → sign W E hRU i= -1) :=
  DiskCovering.N20.Lower.Classification.NormalForms.RingPaths.common_direction W.outerIndex (paths W E hRU) (sign W E hRU)
    (boundary W E hRU) (paths_disjoint W E hRU) (sign_cases W E hRU)
    (nonempty_path W E hRU)

end Word

theorem coherent (W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D)) (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    Forward W E hRU ∨ Backward W E hRU := by
  rcases Word.signs W E hRU with hpos | hneg
  · left
    intro i hi
    have hs := hpos i (Word.path_nonempty W E hRU i hi)
    have hp : (shortRoot E hRU (W.bbiAt i hi)).start=W.outerIndex (W.next.symm i) := by
      by_contra hn
      simp only [Word.sign,dite_eq_left hi,ite_eq_right hn] at hs
      norm_num at hs
    rcases W.bbiAt_endpoints hRU E i hi with hf | hb
    · exact hf
    · exact False.elim (Word.endpoints_ne W i hi (hp.symm.trans hb.1))
  · right
    intro i hi
    have hs := hneg i (Word.path_nonempty W E hRU i hi)
    have hp : (shortRoot E hRU (W.bbiAt i hi)).start≠W.outerIndex (W.next.symm i) := by
      intro he
      simp only [Word.sign,dite_eq_left hi,ite_eq_left he] at hs
      norm_num at hs
    exact (W.bbiAt_endpoints hRU E i hi).resolve_left (fun hf => hp hf.1)

theorem reversed_forward (W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D)) (E : GuardedCycle D)
    (hRU : R ≤ radiusUpper) (hback : Backward W E hRU) : Forward W.reversed E hRU := by
  intro i hi
  let k : Fin W.count := W.next (DiskCovering.N20.Lower.Classification.NormalForms.ForwardWord.reversal W.count i)
  have hk : OuterStep W k := by
    intro he
    apply hi
    change W.reversed.outer (W.next.symm i)=W.reversed.outer i
    rw [W.reversed_outer (W.next.symm i),W.reversal_previous i,W.reversed_outer i]
    have hh : W.outer (DiskCovering.N20.Lower.Classification.NormalForms.ForwardWord.reversal W.count i)=
        W.outer (W.next (DiskCovering.N20.Lower.Classification.NormalForms.ForwardWord.reversal W.count i)) := by
      simpa only [k,Equiv.symm_apply_apply] using he
    exact hh.symm
  have hf : W.reversed.bbiAt i hi=W.bbiAt k hk := by
    apply Subtype.ext
    exact congrArg (fun f : DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.Face D.prepared.center => f.val) (W.reversed_face i)
  have hb := hback k hk
  rw [hf]
  rw [W.reversed_outerIndex_previous i,W.reversed_outerIndex i]
  simpa only [k,Equiv.symm_apply_apply] using hb

/-- There is an actual complete mixed-face order in which every BBI cap
follows the positive original outer-owner order. Reversal only permutes
the same original faces and their same shared BI edges. -/
theorem exists_forward (E : GuardedCycle D) (hRU : R ≤ radiusUpper) :
    ∃ W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D),Forward W E hRU := by
  obtain ⟨W⟩ := DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.order_exists E hRU
  rcases coherent W E hRU with hf | hb
  · exact ⟨W,hf⟩
  · exact ⟨W.reversed,reversed_forward W E hRU hb⟩

end
end DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation
