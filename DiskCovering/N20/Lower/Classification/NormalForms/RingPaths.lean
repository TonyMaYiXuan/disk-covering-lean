module

public import DiskCovering.Geometry.FiniteComplex.FiniteRingWord

meta import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.Geometry.FiniteComplex.FiniteRingWord

@[expose] public section

/-! Coherent direction for disjoint paths that fill a finite ring.  A
closed word supplies the path endpoints; their integer boundaries cancel.
Since each ring edge belongs to exactly one path, the constant total
coefficient is the sign of every nonempty path.  The lemma uses complete
path incidence, never a drawing or an assumed annulus orientation. -/

namespace DiskCovering.N20.Classification.NormalForms.RingPaths

open FiniteDirectedCycles
open scoped BigOperators
noncomputable section

variable {B m : ℕ}

def shortPath (start : Fin B) (span : ℕ) : Finset (Fin B) :=
  (Finset.range span).image (fun t => (finRotate B)^[t] start)

def indicator (path : Finset (Fin B)) (e : Fin B) : ℤ := if e ∈ path then 1 else 0

@[simp] theorem indicator_empty (e : Fin B) : indicator ∅ e=0 := by
  simp [indicator]

theorem shortPath_nonempty (start : Fin B) {span : ℕ} (hspan : 0 < span) :
    (shortPath start span).Nonempty := by
  refine ⟨start,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hspan,?_⟩⟩
  rfl

/-- The original one-, two- and three-edge owner paths have exactly
their two literal endpoints as integer boundary. This is a bounded
finite combinatorial identity, independent of the real covering. -/
theorem shortPath_boundary (hB : 12 ≤ B ∧ B ≤ 14)
    (start v : Fin B) (span : ℕ) (hspan : span ≤ 3) :
    indicator (shortPath start span) v-
      indicator (shortPath start span) ((finRotate B).symm v)=
        (if start=v then (1 : ℤ) else 0)-
          (if (finRotate B)^[span] start=v then 1 else 0) := by
  have hBl := hB.1
  have hBu := hB.2
  interval_cases B <;> interval_cases span <;> revert start v <;> native_decide

def coefficient (paths : Fin m → Finset (Fin B)) (sign : Fin m → ℤ) (e : Fin B) : ℤ :=
  ∑ t : Fin m,sign t*indicator (paths t) e

/-- Cancellation uses the original cyclic word, including stationary
steps with empty paths. -/
theorem coefficient_closed (word : Fin m → Fin B)
    (paths : Fin m → Finset (Fin B)) (sign : Fin m → ℤ)
    (hboundary : ∀ t v,
      sign t*(indicator (paths t) v-indicator (paths t) ((finRotate B).symm v))=
        (if word ((finRotate m).symm t)=v then (1 : ℤ) else 0)-
          (if word t=v then 1 else 0)) :
    ∀ v,coefficient paths sign v=coefficient paths sign ((finRotate B).symm v) := by
  intro v
  apply sub_eq_zero.mp
  unfold coefficient
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub,hboundary]
  rw [Finset.sum_sub_distrib]
  have hperm : (∑ t : Fin m,if word ((finRotate m).symm t)=v then (1 : ℤ) else 0)=
      ∑ t : Fin m,if word t=v then (1 : ℤ) else 0 :=
    Equiv.sum_comp (finRotate m).symm (fun t => if word t=v then (1 : ℤ) else 0)
  rw [hperm,sub_self]

theorem ring_constant (z : Fin B → ℤ)
    (hclosed : ∀ i,z i=z ((finRotate B).symm i)) : ∀ i j,z i=z j := by
  have hstep (i : Fin B) : z (finRotate B i)=z i := by
    simpa only [Equiv.symm_apply_apply] using hclosed (finRotate B i)
  have hiter (i : Fin B) : ∀ q : ℕ,z ((finRotate B)^[q] i)=z i := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [Function.iterate_succ_apply',hstep,ih]
  intro i j
  let zero : Fin B := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have hindex (a : Fin B) : (finRotate B)^[a.val] zero=a := by
    apply Fin.ext
    rw [finRotate_iterate_val]
    simp [zero,Nat.mod_eq_of_lt a.isLt]
  have hi := hiter zero i.val
  have hj := hiter zero j.val
  rw [hindex] at hi hj
  exact hi.trans hj.symm

theorem coefficient_eq_sign (paths : Fin m → Finset (Fin B)) (sign : Fin m → ℤ)
    (hdisjoint : ∀ t u,t ≠ u → Disjoint (paths t) (paths u))
    (t : Fin m) (e : Fin B) (he : e ∈ paths t) : coefficient paths sign e=sign t := by
  classical
  unfold coefficient
  rw [Finset.sum_eq_single t]
  · simp [indicator,he]
  · intro u _ hut
    have hu : e ∉ paths u := by
      intro heu
      exact (Finset.disjoint_left.mp (hdisjoint t u hut.symm)) he heu
    simp [indicator,hu]
  · simp

/-- All nonempty paths in the same closed word follow the same ring
direction. Full coverage is not even needed here once disjointness and
the literal endpoint boundaries have been established. -/
theorem signs_constant (word : Fin m → Fin B)
    (paths : Fin m → Finset (Fin B)) (sign : Fin m → ℤ)
    (hboundary : ∀ t v,
      sign t*(indicator (paths t) v-indicator (paths t) ((finRotate B).symm v))=
        (if word ((finRotate m).symm t)=v then (1 : ℤ) else 0)-
          (if word t=v then 1 else 0))
    (hdisjoint : ∀ t u,t ≠ u → Disjoint (paths t) (paths u))
    (t u : Fin m) (ht : (paths t).Nonempty) (hu : (paths u).Nonempty) : sign t=sign u := by
  obtain ⟨e,he⟩ := ht
  obtain ⟨f,hf⟩ := hu
  have h := ring_constant (coefficient paths sign)
    (coefficient_closed word paths sign hboundary) e f
  rwa [coefficient_eq_sign paths sign hdisjoint t e he,
    coefficient_eq_sign paths sign hdisjoint u f hf] at h

theorem common_direction (word : Fin m → Fin B)
    (paths : Fin m → Finset (Fin B)) (sign : Fin m → ℤ)
    (hboundary : ∀ t v,
      sign t*(indicator (paths t) v-indicator (paths t) ((finRotate B).symm v))=
        (if word ((finRotate m).symm t)=v then (1 : ℤ) else 0)-
          (if word t=v then 1 else 0))
    (hdisjoint : ∀ t u,t ≠ u → Disjoint (paths t) (paths u))
    (hsign : ∀ t,(paths t).Nonempty → sign t=1 ∨ sign t= -1)
    (hne : ∃ t,(paths t).Nonempty) :
    (∀ t,(paths t).Nonempty → sign t=1) ∨
      (∀ t,(paths t).Nonempty → sign t= -1) := by
  obtain ⟨t,ht⟩ := hne
  rcases hsign t ht with h | h
  · left
    intro u hu
    exact (signs_constant word paths sign hboundary hdisjoint u t hu ht).trans h
  · right
    intro u hu
    exact (signs_constant word paths sign hboundary hdisjoint u t hu ht).trans h

/-- Use the actual short-path endpoints to discharge the boundary
identity for a forward mixed step. -/
theorem shortPath_forward (hB : 12 ≤ B ∧ B ≤ 14)
    (start finish v : Fin B) (span : ℕ) (hspan : span ≤ 3)
    (hfinish : (finRotate B)^[span] start=finish) :
    (1 : ℤ)*(indicator (shortPath start span) v-
      indicator (shortPath start span) ((finRotate B).symm v))=
        (if start=v then (1 : ℤ) else 0)-(if finish=v then 1 else 0) := by
  simpa only [one_mul,hfinish] using shortPath_boundary hB start v span hspan

/-- Reversing the step negates its integer boundary, while retaining
exactly the same original undirected owner edges. -/
theorem shortPath_reverse (hB : 12 ≤ B ∧ B ≤ 14)
    (start finish v : Fin B) (span : ℕ) (hspan : span ≤ 3)
    (hfinish : (finRotate B)^[span] start=finish) :
    (-1 : ℤ)*(indicator (shortPath start span) v-
      indicator (shortPath start span) ((finRotate B).symm v))=
        (if finish=v then (1 : ℤ) else 0)-(if start=v then 1 else 0) := by
  rw [shortPath_boundary hB start v span hspan,hfinish]
  ring

end
end DiskCovering.N20.Classification.NormalForms.RingPaths
