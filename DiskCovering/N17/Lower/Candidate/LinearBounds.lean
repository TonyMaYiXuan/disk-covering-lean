module

public import DiskCovering.N17.Lower.Candidate.StageCertificate

@[expose] public section

/-! A finite affine proof language for all candidate phase constraints.

Its atoms are actual gap bounds, the preceding frozen state, and checked
paths in the complete original rod graph.  A combination is checked in
all twelve independent gap coordinates.  The coefficient of the one
whole-circle equality is allowed either sign.  This replaces repeated
path telescoping and endpoint-domain proofs without assuming symmetry.
-/

namespace DiskCovering.N17.Lower.Candidate.LinearBounds

open scoped BigOperators
open Exact.Interval
open Classification.DirectCertificate

noncomputable def linear (c : Fin 12 → ℚ) (a : Fin 12 → ℝ) : ℝ :=
  ∑ i, (c i : ℝ)*a i

def basis (i : Fin 12) (j : Fin 12) : ℚ := if i=j then 1 else 0
def «prefix» (i : ℕ) (j : Fin 12) : ℚ := if j.val < i then 1 else 0

theorem linear_basis (i : Fin 12) (a : Fin 12 → ℝ) : linear (basis i) a = a i := by
  simp [linear,basis, apply_ite]

theorem linear_prefix (i : Fin 12) (a : Fin 12 → ℝ) :
    linear («prefix» i.val) a = phase a i := by
  unfold linear «prefix» phase
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val < i.val <;> simp [h]

theorem linear_neg (c : Fin 12 → ℚ) (a : Fin 12 → ℝ) :
    linear (fun i => -c i) a = -linear c a := by
  simp only [linear,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

theorem linear_sub (c d : Fin 12 → ℚ) (a : Fin 12 → ℝ) :
    linear (fun i => c i-d i) a = linear c a-linear d a := by
  simp only [linear,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

inductive Atom where
  | gapLower (i : Fin 12)
  | gapUpper (i : Fin 12)
  | phaseLower (i : Fin 12)
  | phaseUpper (i : Fin 12)
  | centeredLower (i : Fin 10)
  | centeredUpper (i : Fin 10)
  | rodArc (e : DifferenceEdge)
  deriving DecidableEq, Repr

def Atom.coefficient : Atom → Fin 12 → ℚ
  | .gapLower i, j => -basis i j
  | .gapUpper i, j => basis i j
  | .phaseLower i, j => -«prefix» i.val j
  | .phaseUpper i, j => «prefix» i.val j
  | .centeredLower i, j => (Stages.Claim.mk (some i) false 0).coefficient j.val
  | .centeredUpper i, j => (Stages.Claim.mk (some i) true 0).coefficient j.val
  | .rodArc e, j => «prefix» e.target j-«prefix» e.source j

def Atom.rhs (s : DiskCovering.N17.Lower.Candidate.Stages.State) : Atom → ℚ
  | .gapLower _ => 0
  | .gapUpper _ => DiskCovering.N17.Lower.Candidate.gapUpper
  | .phaseLower i => -(s.phase i).lo
  | .phaseUpper i => (s.phase i).hi
  | .centeredLower i => -(s.centered i).lo
  | .centeredUpper i => (s.centered i).hi
  | .rodArc e => (e.weight : ℚ)/100000

def Atom.check (s : DiskCovering.N17.Lower.Candidate.Stages.State) : Atom → Bool
  | .centeredLower _ | .centeredUpper _ => s.useCentered
  | .rodArc e => differenceEdgeCheck candidateFaces e
  | _ => true

theorem Atom.sound (s : DiskCovering.N17.Lower.Candidate.Stages.State) (X : PhysicalRealization)
    (hs : s.Holds (phase X.gap)) (a : Atom) (ha : a.check s = true) :
    linear a.coefficient X.gap ≤ (a.rhs s : ℝ) := by
  cases a with
  | gapLower i =>
      unfold Atom.coefficient Atom.rhs
      simp only [Rat.cast_zero]
      change linear (fun j => -basis i j) X.gap ≤ 0
      rw [linear_neg, linear_basis]
      linarith [X.gap_nonneg i]
  | gapUpper i =>
      change linear (basis i) X.gap ≤ (DiskCovering.N17.Lower.Candidate.gapUpper : ℝ)
      rw [linear_basis]
      exact X.gap_upper i
  | phaseLower i =>
      have h := (hs.1 i).1
      change linear (fun j => -«prefix» i.val j) X.gap ≤ (-(s.phase i).lo : ℚ)
      rw [linear_neg, linear_prefix, Rat.cast_neg]
      linarith
  | phaseUpper i =>
      change linear («prefix» i.val) X.gap ≤ ((s.phase i).hi : ℝ)
      rw [linear_prefix]
      exact (hs.1 i).2
  | centeredLower i =>
      have h := (hs.2 ha i).1
      have he := Stages.Claim.value_phase (Stages.Claim.mk (some i) false 0) X.gap
      change (∑ j : Fin 12, (((Stages.Claim.mk (some i) false 0).coefficient j.val : ℚ) : ℝ) * X.gap j) ≤ _
      rw [← he]
      simp only [Stages.Claim.value,Atom.rhs,Rat.cast_neg,Bool.false_eq_true,ite_false]
      linarith
  | centeredUpper i =>
      have h := (hs.2 ha i).2
      have he := Stages.Claim.value_phase (Stages.Claim.mk (some i) true 0) X.gap
      change (∑ j : Fin 12, (((Stages.Claim.mk (some i) true 0).coefficient j.val : ℚ) : ℝ) * X.gap j) ≤ _
      rw [← he]
      simpa [Stages.Claim.value,Atom.rhs] using h
  | rodArc e =>
      have hcheck : differenceEdgeCheck candidateFaces e = true := ha
      have hindices := hcheck
      simp only [differenceEdgeCheck,Bool.and_eq_true,decide_eq_true_eq] at hindices
      have hsrc : e.source<12 := hindices.1.1
      have htgt : e.target<12 := hindices.1.2
      have h := checked_edge_bound X.lifted
        (by norm_num [localizationRadiusUpper])
        (by norm_num [localizationRadiusUpper,DiskCovering.N17.Lower.Classification.structuralUpper]) e hcheck
      change 100000*X.turnNat e.target-100000*X.turnNat e.source ≤ (e.weight : ℝ) at h
      simp only [DiskCovering.N17.Lower.Candidate.PhysicalRealization.turnNat,dite_eq_left hsrc,dite_eq_left htgt] at h
      change linear (fun j => «prefix» e.target j-«prefix» e.source j) X.gap ≤
        (((e.weight : ℚ)/100000 : ℚ) : ℝ)
      rw [linear_sub,linear_prefix (⟨e.target,htgt⟩ : Fin 12),
        linear_prefix (⟨e.source,hsrc⟩ : Fin 12)]
      push_cast
      linarith

structure Combination (m : ℕ) where
  weight : Fin m → ℚ
  whole : ℚ

def Combination.check {m : ℕ} (s : DiskCovering.N17.Lower.Candidate.Stages.State) (atoms : Fin m → Atom)
    (c : Combination m) (target : Fin 12 → ℚ) (rhs : ℚ) : Bool := decide (
  (∀ k, 0 ≤ c.weight k) ∧
  (∀ j, target j = c.whole + ∑ k, c.weight k*(atoms k).coefficient j) ∧
  c.whole + (∑ k, c.weight k*(atoms k).rhs s) ≤ rhs)

theorem Combination.sound {m : ℕ} (s : DiskCovering.N17.Lower.Candidate.Stages.State) (atoms : Fin m → Atom)
    (c : Combination m) (hatoms : ∀ k, c.weight k ≠ 0 → (atoms k).check s = true)
    (target : Fin 12 → ℚ) (rhs : ℚ) (hc : c.check s atoms target rhs = true)
    (X : PhysicalRealization) (hs : s.Holds (phase X.gap)) :
    linear target X.gap ≤ (rhs : ℝ) := by
  have hh : (∀ k, 0 ≤ c.weight k) ∧
      (∀ j, target j = c.whole + ∑ k, c.weight k*(atoms k).coefficient j) ∧
      c.whole + (∑ k, c.weight k*(atoms k).rhs s) ≤ rhs := by
    simpa only [check,decide_eq_true_eq] using hc
  have hid : linear target X.gap = (c.whole : ℝ) +
      ∑ k, (c.weight k : ℝ)*linear (atoms k).coefficient X.gap := by
    unfold linear
    simp_rw [hh.2.1,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,add_mul,
      Finset.sum_add_distrib,Finset.sum_mul]
    rw [← Finset.mul_sum,X.gap_sum,mul_one]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsum : (∑ k, (c.weight k : ℝ)*linear (atoms k).coefficient X.gap) ≤
      ∑ k, (c.weight k : ℝ)*((atoms k).rhs s : ℝ) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : c.weight k = 0
    · simp [hk]
    · exact mul_le_mul_of_nonneg_left ((atoms k).sound s X hs (hatoms k hk))
        (by exact_mod_cast hh.1 k)
  have hr : (c.whole : ℝ)+(∑ k, (c.weight k : ℝ)*((atoms k).rhs s : ℝ)) ≤
      (rhs : ℝ) := by exact_mod_cast hh.2.2
  rw [hid]
  linarith

end DiskCovering.N17.Lower.Candidate.LinearBounds
