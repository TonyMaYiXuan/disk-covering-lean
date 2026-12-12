module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic



@[expose] public section

/-!
Sparse exact nonnegative combinations with a checked box-residual allowance.
The checker does not certify the origin of the primitive inequalities.  Its
soundness theorem explicitly requires those inequalities for the same real
vector.  Later derived bounds are proved sequentially, never assumed.
-/

namespace DiskCovering.N25.Lower.Exact.LinearCertificate

open scoped BigOperators

abbrev Form := Array (Nat × ℚ)

def coefficient (a : Form) (i : Nat) : ℚ :=
  ∑ j : Fin a.size, if a[j].1 = i then a[j].2 else 0

structure Row where
  form : Form
  upper : ℚ
  deriving Repr, Inhabited, DecidableEq

structure Box where
  lower : Array ℚ
  upper : Array ℚ
  deriving Repr, Inhabited, DecidableEq

structure Combination where
  objective : Form
  terms : Array (Nat × ℚ)
  claimed : ℚ
  deriving Repr, Inhabited, DecidableEq

def getRow (rows : Array Row) (i : Nat) : Row :=
  if h : i < rows.size then rows[i] else default

def combinedCoefficient (rows : Array Row) (c : Combination) (i : Nat) : ℚ :=
  ∑ j : Fin c.terms.size,
    c.terms[j].2 * coefficient (getRow rows c.terms[j].1).form i

def residue (rows : Array Row) (c : Combination) (i : Nat) : ℚ :=
  coefficient c.objective i - combinedCoefficient rows c i

def weightedUpper (rows : Array Row) (c : Combination) : ℚ :=
  ∑ j : Fin c.terms.size, c.terms[j].2 * (getRow rows c.terms[j].1).upper

def correction (box : Box) (rows : Array Row) (c : Combination) : ℚ :=
  ∑ i : Fin box.lower.size,
    max (residue rows c i.val * box.lower[i])
      (residue rows c i.val * box.upper.getD i.val 0)

def checkCombination (box : Box) (rows : Array Row) (c : Combination) : Bool :=
  decide (box.upper.size = box.lower.size ∧
    (∀ j : Fin c.terms.size, c.terms[j].1 < rows.size ∧ 0 ≤ c.terms[j].2) ∧
    (∀ t ∈ c.objective.toList, t.1 < box.lower.size) ∧
    weightedUpper rows c + correction box rows c ≤ c.claimed)

noncomputable def eval (n : Nat) (a : Form) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (coefficient a i.val : ℝ)*x i

def Box.Contains (box : Box) (x : Fin box.lower.size → ℝ) : Prop :=
  ∀ i : Fin box.lower.size, ((box.lower[i] : ℚ) : ℝ) ≤ x i ∧
    x i ≤ (box.upper.getD i.val 0 : ℝ)

def Row.Holds {n : Nat} (r : Row) (x : Fin n → ℝ) : Prop :=
  eval n r.form x ≤ (r.upper : ℝ)

private theorem residue_bound {l u x r : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    r*x ≤ max (r*l) (r*u) := by
  by_cases hr : 0 ≤ r
  · exact (mul_le_mul_of_nonneg_left hu hr).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hl (by linarith)).trans (le_max_left _ _)

private theorem combined_eval (rows : Array Row) (c : Combination)
    (n : Nat) (x : Fin n → ℝ) :
    (∑ i : Fin n, (combinedCoefficient rows c i.val : ℝ)*x i) =
      ∑ j : Fin c.terms.size, (c.terms[j].2 : ℝ)*
        eval n (getRow rows c.terms[j].1).form x := by
  simp only [combinedCoefficient, eval]
  push_cast
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem combination_sound_selected (box : Box) (rows : Array Row) (c : Combination)
    (hcheck : checkCombination box rows c = true)
    (x : Fin box.lower.size → ℝ) (hx : box.Contains x)
    (hrows : ∀ j : Fin c.terms.size,
      (getRow rows c.terms[j].1).Holds x) :
    eval box.lower.size c.objective x ≤ (c.claimed : ℝ) := by
  have hh := of_decide_eq_true hcheck
  rcases hh with ⟨_,hterms,_,hupper⟩
  have hrow (j : Fin c.terms.size) :
      eval box.lower.size (getRow rows c.terms[j].1).form x ≤
        ((getRow rows c.terms[j].1).upper : ℝ) := by
    exact hrows j
  have hsum : (∑ j : Fin c.terms.size, (c.terms[j].2 : ℝ)*
      eval box.lower.size (getRow rows c.terms[j].1).form x) ≤
      (weightedUpper rows c : ℝ) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin c.terms.size) _ =>
      mul_le_mul_of_nonneg_left (hrow j)
        (show 0 ≤ (c.terms[j].2 : ℝ) by exact_mod_cast (hterms j).2))
    simpa [weightedUpper] using h
  have hcorr : (∑ i : Fin box.lower.size, (residue rows c i.val : ℝ)*x i) ≤
      (correction box rows c : ℝ) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin box.lower.size) _ =>
      residue_bound (r := (residue rows c i.val : ℝ)) (hx i).1 (hx i).2)
    simpa [correction] using h
  have hid : eval box.lower.size c.objective x =
      (∑ j : Fin c.terms.size, (c.terms[j].2 : ℝ)*
        eval box.lower.size (getRow rows c.terms[j].1).form x) +
      ∑ i : Fin box.lower.size, (residue rows c i.val : ℝ)*x i := by
    rw [← combined_eval rows c box.lower.size x, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [residue,Rat.cast_sub]
    ring
  rw [hid]
  calc
    _ ≤ (weightedUpper rows c : ℝ)+(correction box rows c : ℝ) := add_le_add hsum hcorr
    _ ≤ (c.claimed : ℝ) := by exact_mod_cast hupper

/-- The familiar all-row interface follows from the selected-row theorem.
The selected interface is needed when a primitive is first justified only
after earlier derived facts have been proved. -/
theorem combination_sound (box : Box) (rows : Array Row) (c : Combination)
    (hcheck : checkCombination box rows c = true)
    (x : Fin box.lower.size → ℝ) (hx : box.Contains x)
    (hrows : ∀ r ∈ rows.toList, r.Holds x) :
    eval box.lower.size c.objective x ≤ (c.claimed : ℝ) := by
  apply combination_sound_selected box rows c hcheck x hx
  intro j
  have hj := ((of_decide_eq_true hcheck).2.1 j).1
  apply hrows
  simpa only [getRow,dite_eq_left hj] using
    (Array.getElem_mem_toList hj : rows[c.terms[j].1]∈rows.toList)

def Combination.row (c : Combination) : Row := ⟨c.objective,c.claimed⟩

def derive (box : Box) : Array Row → List Combination → Option (Array Row)
  | rows, [] => some rows
  | rows, c::cs =>
      if checkCombination box rows c then derive box (rows.push c.row) cs else none

theorem derive_sound (box : Box) (x : Fin box.lower.size → ℝ) (hx : box.Contains x)
    (certificates : List Combination) (rows out : Array Row)
    (hrows : ∀ r ∈ rows.toList, r.Holds x)
    (h : derive box rows certificates = some out) : ∀ r ∈ out.toList, r.Holds x := by
  induction certificates generalizing rows with
  | nil =>
    have he : rows = out := Option.some.inj h
    simpa [he] using hrows
  | cons c cs ih =>
    simp only [derive] at h
    split_ifs at h with hc
    · apply ih (rows.push c.row) ?_ h
      intro r hr
      simp only [Array.toList_push,List.mem_append,List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hrows r hr
      · exact combination_sound box rows c hc x hx hrows

structure Program where
  box : Box
  primitive : Array Row
  derived : Array Combination
  closing : Combination
  deriving Repr, Inhabited, DecidableEq

def checkProgram (p : Program) : Bool :=
  match derive p.box p.primitive p.derived.toList with
  | none => false
  | some rows => checkCombination p.box rows p.closing &&
      decide (p.closing.objective = #[] ∧ p.closing.claimed < 0)

/-- This proves the exact algebraic combination only.  A geometric adapter
must establish every primitive inequality for one common variable vector. -/
theorem program_excludes (p : Program) (hc : checkProgram p = true)
    (x : Fin p.box.lower.size → ℝ) (hx : p.box.Contains x)
    (hprimitive : ∀ r ∈ p.primitive.toList, r.Holds x) : False := by
  unfold checkProgram at hc
  split at hc
  · simp at hc
  · rename_i rows hd
    have hparts := Bool.and_eq_true_iff.mp hc
    have hshape : p.closing.objective = #[] ∧ p.closing.claimed < 0 :=
      of_decide_eq_true hparts.2
    have hrows := derive_sound p.box x hx p.derived.toList p.primitive rows hprimitive hd
    have hu := combination_sound p.box rows p.closing hparts.1 x hx hrows
    have hz : eval p.box.lower.size p.closing.objective x = 0 := by
      have hzero (i : Nat) : coefficient #[] i = 0 := by
        unfold coefficient
        exact Fin.sum_univ_zero _
      simp [hshape.1, eval, hzero]
    have hn : (p.closing.claimed : ℝ) < 0 := by exact_mod_cast hshape.2
    linarith

end DiskCovering.N25.Lower.Exact.LinearCertificate
