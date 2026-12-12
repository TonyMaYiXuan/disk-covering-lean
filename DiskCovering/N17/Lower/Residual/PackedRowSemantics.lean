module

public import DiskCovering.Energy.Graph.SparseGramData
public import DiskCovering.N17.Lower.Residual.CosineSources

@[expose] public section

/-! Exact semantics of the packed source rows.  In particular an off-diagonal
packed coefficient denotes one dot product, even though the full symmetric
matrix stores one half on each side.  Index bounds are explicit hypotheses;
the extension by zero below does not make malformed source indices valid.
-/

namespace DiskCovering.N17.Lower.Residual

open scoped BigOperators
open Energy.Graph.GramAffineBound Energy.Graph.Exact.SparseGram

@[simp] theorem cast_rat_ite (p : Prop) [Decidable p] (a b : ℚ) :
    ((if p then a else b : ℚ) : ℝ) = if p then (a : ℝ) else (b : ℝ) := by
  split_ifs <;> rfl

noncomputable def extend {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then x ⟨i, h⟩ else 0

@[simp] theorem extend_fin {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    extend x i.val = x i := by simp [extend, i.isLt]

def packedAtom (a b i j : Nat) (v : ℚ) : ℚ :=
  if i = a ∧ j = b then if a = b then v else v/2
  else if i = b ∧ j = a then v/2 else 0

theorem packedAtom_sym (a b i j : Nat) (v : ℚ) :
    packedAtom a b i j v =
      (if i = a ∧ j = b then v/2 else 0) +
      (if i = b ∧ j = a then v/2 else 0) := by
  by_cases hab : a = b
  · subst b
    by_cases h : i = a ∧ j = a <;> simp [packedAtom, h]
  · by_cases h : i = a ∧ j = b
    · simp [packedAtom, hab, h]
    · simp [packedAtom, h]

private theorem fin_pair_eq_iff {n : ℕ} (a b : Fin n) (ij : Fin n × Fin n) :
    (ij.1.val = a.val ∧ ij.2.val = b.val) ↔ ij = (a, b) := by
  constructor
  · intro h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · intro h
    subst ij
    exact ⟨rfl, rfl⟩

theorem packedAtom_eval {n : ℕ} (a b : Fin n) (v : ℚ)
    (x y : Fin n → ℝ) :
    (∑ ij : Fin n × Fin n,
      (packedAtom a.val b.val ij.1.val ij.2.val v : ℝ) *
        (x ij.1*x ij.2+y ij.1*y ij.2)) =
      (v : ℝ) * (x a*x b+y a*y b) := by
  classical
  simp_rw [packedAtom_sym, fin_pair_eq_iff]
  simp only [Rat.cast_add, cast_rat_ite, add_mul, Finset.sum_add_distrib]
  simp only [ite_mul, Rat.cast_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Rat.cast_div, Rat.cast_ofNat]
  ring

theorem gramList_eval {n : ℕ} (terms : List (Nat × Nat × ℚ))
    (hindex : ∀ t ∈ terms, t.1 < n ∧ t.2.1 < n)
    (x y : Fin n → ℝ) :
    (∑ ij : Fin n × Fin n,
      (((terms.map fun t => packedAtom t.1 t.2.1 ij.1.val ij.2.val t.2.2).sum : ℚ) : ℝ) *
        (x ij.1*x ij.2+y ij.1*y ij.2)) =
      (terms.map fun t => (t.2.2 : ℝ) *
        (extend x t.1*extend x t.2.1 + extend y t.1*extend y t.2.1)).sum := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have ht := hindex t (by simp)
    have hr : ∀ u ∈ rest, u.1 < n ∧ u.2.1 < n :=
      fun u hu => hindex u (List.mem_cons_of_mem t hu)
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul,
      Finset.sum_add_distrib]
    rw [ih hr]
    have hatom := packedAtom_eval (⟨t.1, ht.1⟩ : Fin n)
      (⟨t.2.1, ht.2⟩ : Fin n) t.2.2 x y
    simpa only [extend, dite_eq_left ht.1, dite_eq_left ht.2] using congrArg
      (fun z => z + (rest.map fun u => (u.2.2 : ℝ) *
        (extend x u.1*extend x u.2.1 + extend y u.1*extend y u.2.1)).sum) hatom

theorem phaseAtom_eval {b : ℕ} (a : Fin b) (v : ℚ) (phase : Fin b → ℝ) :
    (∑ j, ((if j.val = a.val then v else 0 : ℚ) : ℝ) * phase j) =
      (v : ℝ) * phase a := by
  classical
  have he (j : Fin b) : j.val = a.val ↔ j = a := ⟨Fin.ext, congrArg Fin.val⟩
  simp only [he, cast_rat_ite, Rat.cast_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem phaseList_eval {b : ℕ} (terms : List (Nat × ℚ))
    (hindex : ∀ t ∈ terms, t.1 < b) (phase : Fin b → ℝ) :
    (∑ j, (((terms.map fun t => if j.val = t.1 then t.2 else 0).sum : ℚ) : ℝ) * phase j) =
      (terms.map fun t => (t.2 : ℝ) * extend phase t.1).sum := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have ht := hindex t (by simp)
    have hr : ∀ u ∈ rest, u.1 < b := fun u hu => hindex u (List.mem_cons_of_mem t hu)
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul,
      Finset.sum_add_distrib]
    rw [ih hr]
    have hatom := phaseAtom_eval (⟨t.1, ht⟩ : Fin b) t.2 phase
    simpa only [extend, dite_eq_left ht] using congrArg
      (fun z => z + (rest.map fun u => (u.2 : ℝ) * extend phase u.1).sum) hatom

/-- Direct interpretation of all packed terms in the exact original row. -/
theorem PackedRow.eval_expansion {n b : ℕ} (r : PackedRow)
    (hg : ∀ t ∈ r.gram.toList, t.1 < n ∧ t.2.1 < n)
    (ha : ∀ t ∈ r.phase.toList, t.1 < b)
    (x y : Fin n → ℝ) (phase : Fin b → ℝ) :
    (r.toRow n b).eval (coordinates x y phase) =
      (r.gram.toList.map fun t => (t.2.2 : ℝ) *
        (extend x t.1*extend x t.2.1 + extend y t.1*extend y t.2.1)).sum +
      (r.phase.toList.map fun t => (t.2 : ℝ) * extend phase t.1).sum := by
  unfold Energy.Graph.GramAffineBound.Row.eval linear
  simp only [Energy.Graph.Exact.SparseGram.PackedRow.toRow, coordinates, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  change (∑ ij : Fin n × Fin n,
      (((r.gram.toList.map fun t => packedAtom t.1 t.2.1 ij.1.val ij.2.val t.2.2).sum : ℚ) : ℝ) *
        (x ij.1*x ij.2+y ij.1*y ij.2)) +
    (∑ j, (((r.phase.toList.map fun t => if j.val = t.1 then t.2 else 0).sum : ℚ) : ℝ) *
      phase j) = _
  rw [gramList_eval _ hg, phaseList_eval _ ha]

/-- A named cosine use specifies the original interval and the actual sum of
independent gap variables.  It never replaces those variables by a symmetry.
-/
structure CosineUse where
  envelope : Fin 903
  left : Nat
  right : Nat
  gapIndices : List Nat

noncomputable def CosineUse.arc {b : ℕ} (u : CosineUse) (gap : Fin b → ℝ) : ℝ :=
  (u.gapIndices.map (extend gap)).sum

/-- Semantic form of a pair of original cosine rows.  The coefficient identities
can be checked on the actual finite input independently of the real variables.
-/
theorem cosine_rows_of_envelope {n b : ℕ} (u : CosineUse)
    (lowerRow upperRow : PackedRow) (x y : Fin n → ℝ) (gap : Fin b → ℝ)
    (hlower : (lowerRow.toRow n b).eval (coordinates x y gap) =
      -(extend x u.left*extend x u.right + extend y u.left*extend y u.right) +
        (CosineEnvelope.Actual.sourceEnvelope u.envelope).p * u.arc gap)
    (hupper : (upperRow.toRow n b).eval (coordinates x y gap) =
      (extend x u.left*extend x u.right + extend y u.left*extend y u.right) -
        (CosineEnvelope.Actual.sourceEnvelope u.envelope).p * u.arc gap)
    (hrhsLower : lowerRow.rhs = -(CosineEnvelope.Actual.sourceEnvelope u.envelope).lower)
    (hrhsUpper : upperRow.rhs = (CosineEnvelope.Actual.sourceEnvelope u.envelope).upper)
    (hgram : extend x u.left*extend x u.right + extend y u.left*extend y u.right =
      Real.cos (2*Real.pi*u.arc gap))
    (hdomain : ((CosineEnvelope.Actual.sourceEnvelope u.envelope).lo : ℝ) ≤ u.arc gap ∧
      u.arc gap ≤ ((CosineEnvelope.Actual.sourceEnvelope u.envelope).hi : ℝ)) :
    (lowerRow.toRow n b).eval (coordinates x y gap) ≤ lowerRow.rhs ∧
      (upperRow.toRow n b).eval (coordinates x y gap) ≤ upperRow.rhs := by
  have h := CosineEnvelope.Actual.source_sound u.envelope hdomain
  rw [hlower, hupper, hrhsLower, hrhsUpper, hgram]
  push_cast
  constructor <;> linarith [h.1, h.2]

end DiskCovering.N17.Lower.Residual
