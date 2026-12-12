module

public import DiskCovering.N22.Lower.Classification.D3AnnulusConstruction

@[expose] public section

/-!
Original-circle coordinates of the constructed D3 annulus.  The optional
ear fan is an actual C index.  A fan advances by its core steps in the
original owner circle, with one additional original owner exactly when
it crosses the unique removed ear tip.  These formulas keep the same
physical owner labels for the finite network consumers.
-/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle.D3Annulus

variable {D : StrictVoronoiCover} {C : D.ActualAngularCycle} (A : C.D3Annulus)

def earFan : Option (Fin C.cycle.length) :=
  match h:A.ear with
  | none => none
  | some e => some (Classical.choose (A.ear_location e h))

theorem earFan_isSome : A.earFan.isSome=A.ear.isSome := by
  unfold earFan
  split <;> simp_all

theorem earFan_spec {i : Fin C.cycle.length} (hi : A.earFan=some i) :
    ∃ e:Fin D.B,A.ear=some e ∧ A.gap i=0 ∧
      C.previousOwner i=D.ownerPrevious e ∧ C.nextOwner i=D.boundary.next e := by
  unfold earFan at hi
  split at hi
  · contradiction
  · rename_i e he
    have hchoice : Classical.choose (A.ear_location e he)=i := Option.some.inj hi
    refine ⟨e,he,?_⟩
    exact hchoice ▸ Classical.choose_spec (A.ear_location e he)

theorem earFan_eq_of_location (hcount : C.cycle.length=C.K)
    (e : Fin D.B) (he : A.ear=some e) (i : Fin C.cycle.length)
    (_hgap : A.gap i=0) (_hprev : C.previousOwner i=D.ownerPrevious e)
    (hnext : C.nextOwner i=D.boundary.next e) : A.earFan=some i := by
  let j := Classical.choose (A.ear_location e he)
  have hj := Classical.choose_spec (A.ear_location e he)
  have hji : j=i := C.owners_injective_of_equal_count hcount (hj.2.2.trans hnext.symm)
  have hmap : A.earFan=some j := by
    unfold earFan
    split
    · rename_i hnone
      rw [he] at hnone
      contradiction
    · rename_i found hfound
      have heq : found=e := Option.some.inj (hfound.symm.trans he)
      subst found
      rfl
  simpa only [hji] using hmap

theorem earFan_gap {i : Fin C.cycle.length} (hi : A.earFan=some i) : A.gap i=0 := by
  obtain ⟨e,he,hgap,hprev,hnext⟩ := A.earFan_spec hi
  exact hgap

def fanOwner (i : Fin C.cycle.length) (t : ℕ) : Fin D.B :=
  A.owner ((finRotate A.count)^[t] (A.supportIndex (C.previous i)))

@[simp] theorem fanOwner_zero (i : Fin C.cycle.length) :
    A.fanOwner i 0=C.previousOwner i := A.support_owner (C.previous i)

theorem fanOwner_end (i : Fin C.cycle.length) :
    A.fanOwner i (A.gap i+1)=C.nextOwner i := by
  unfold fanOwner
  rw [A.support_successor,A.support_owner]

theorem fanOwner_succ (i : Fin C.cycle.length) (t : ℕ) :
    A.fanOwner i (t+1)=
      if A.ear=some (D.boundary.next (A.fanOwner i t))
      then D.boundary.next (D.boundary.next (A.fanOwner i t))
      else D.boundary.next (A.fanOwner i t) := by
  unfold fanOwner
  rw [Function.iterate_succ_apply',A.owner_successor]

theorem skip_forces_earFan (hcount : C.cycle.length=C.K)
    (i : Fin C.cycle.length) (t : ℕ) (ht : t<A.gap i+1)
    (he : A.ear=some (D.boundary.next (A.fanOwner i t))) :
    A.earFan=some i := by
  obtain ⟨j,hgap,hprev,hnext⟩ := A.ear_location _ he
  have hcur : C.previousOwner j=A.fanOwner i t := by
    simpa only [D.owner_previous_next] using hprev
  have hsupport : A.fanOwner i t∈C.supportOwners :=
    (C.mem_supportOwners _).mpr ⟨C.previous j,hcur⟩
  have hz : t=0 := by
    rcases A.fan_support_only_endpoints i t ht.le hsupport with h | h
    · exact h
    · omega
  have hsame : C.previousOwner j=C.previousOwner i := by
    simpa only [hz,A.fanOwner_zero] using hcur
  have hji : j=i := (finRotate C.cycle.length).symm.injective
    (C.owners_injective_of_equal_count hcount hsame)
  subst j
  exact A.earFan_eq_of_location hcount _ he i hgap hprev hnext

theorem fanOwner_original_of_not_ear (hcount : C.cycle.length=C.K)
    (i : Fin C.cycle.length) (hne : A.earFan≠some i)
    (t : ℕ) (ht : t≤A.gap i+1) :
    A.fanOwner i t=D.ownerAdvance (C.previousOwner i) t := by
  induction t with
  | zero => simp only [A.fanOwner_zero,D.ownerAdvance_zero]
  | succ t ih =>
    have ht' : t<A.gap i+1 := by omega
    have hnot : A.ear≠some (D.boundary.next (A.fanOwner i t)) := by
      intro hskip
      exact hne (A.skip_forces_earFan hcount i t ht' hskip)
    rw [A.fanOwner_succ,ite_eq_right hnot,ih (by omega),D.ownerAdvance_succ]

theorem fanOwner_original_of_ear (_hcount : C.cycle.length=C.K)
    (i : Fin C.cycle.length) (hi : A.earFan=some i)
    (t : ℕ) (ht : t≤A.gap i+1) :
    A.fanOwner i t=D.ownerAdvance (C.previousOwner i) (t+if 0<t then 1 else 0) := by
  obtain ⟨e,he,hgap,hprev,hnext⟩ := A.earFan_spec hi
  have ht01 : t=0 ∨ t=1 := by omega
  rcases ht01 with rfl | rfl
  · simp only [A.fanOwner_zero,lt_self_iff_false,ite_false,Nat.zero_add,D.ownerAdvance_zero]
  · have hskip : A.ear=some (D.boundary.next (C.previousOwner i)) := by
      rw [hprev,D.owner_next_previous]
      exact he
    change A.fanOwner i (0+1)=D.ownerAdvance (C.previousOwner i) 2
    rw [A.fanOwner_succ,A.fanOwner_zero,ite_eq_left hskip,D.ownerAdvance_two]

/-- Coordinates of every actual core-fan owner in the original B=14
circle; the skipped original owner is charged only to its actual fan. -/
theorem fanOwner_original (hcount : C.cycle.length=C.K)
    (i : Fin C.cycle.length) (t : ℕ) (ht : t≤A.gap i+1) :
    A.fanOwner i t=D.ownerAdvance (C.previousOwner i)
      (t+if A.earFan=some i ∧ 0<t then 1 else 0) := by
  by_cases hi : A.earFan=some i
  · simpa only [hi,true_and] using A.fanOwner_original_of_ear hcount i hi t ht
  · simpa only [hi,false_and,ite_false,Nat.add_zero] using
      A.fanOwner_original_of_not_ear hcount i hi t ht

theorem original_support_successor (hcount : C.cycle.length=C.K)
    (i : Fin C.cycle.length) :
    C.nextOwner i=D.ownerAdvance (C.previousOwner i)
      (A.gap i+1+if A.earFan=some i then 1 else 0) := by
  have h := A.fanOwner_original hcount i (A.gap i+1) (le_refl _)
  have hp : 0<A.gap i+1 := by omega
  simpa only [A.fanOwner_end,hp,and_true] using h

theorem actual_fan_face_original (hcount : C.cycle.length=C.K)
    (i : Fin C.cycle.length) (t : Fin (A.gap i+1)) :
    (A.face i t).val={C.cycle.vertex i,
      D.boundary.owner (D.ownerAdvance (C.previousOwner i)
        (t.val+if A.earFan=some i ∧ 0<t.val then 1 else 0)),
      D.boundary.owner (D.ownerAdvance (C.previousOwner i)
        (t.val+1+if A.earFan=some i ∧ 0<t.val+1 then 1 else 0))} := by
  have hf := A.face_eq i t
  change (A.face i t).val={C.cycle.vertex i,
    D.boundary.owner (A.fanOwner i t.val),D.boundary.owner (A.fanOwner i (t.val+1))} at hf
  rw [A.fanOwner_original hcount i t.val (by omega),
    A.fanOwner_original hcount i (t.val+1) (by omega)] at hf
  exact hf

end StrictVoronoiCover.ActualAngularCycle.D3Annulus
end
end DiskCovering.N22.Lower.Classification
