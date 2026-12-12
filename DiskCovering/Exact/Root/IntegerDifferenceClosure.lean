module

public import Mathlib.Tactic

@[expose] public section

/-! Materialized Floyd closure for exact integer difference constraints.
The caller chooses the scale and a valid initial bound; every relaxation is
proved sound for the same real vector. -/
namespace DiskCovering.Exact.Root.IntegerDifferenceClosure

structure Edge where
  source : ℕ
  target : ℕ
  weight : ℤ
  deriving DecidableEq, Repr

def edgeFold (i j : ℕ) : List Edge → ℤ → ℤ
  | [], acc => acc
  | e :: es, acc => edgeFold i j es
      (if e.source == i && e.target == j then min acc e.weight else acc)

def baseWeight (top : ℤ) (edges : List Edge) (i j : ℕ) : ℤ :=
  edgeFold i j edges (if i = j then 0 else top)

def matrixGet {B : ℕ} (top : ℤ) (M : Array (Array ℤ)) (i j : Fin B) : ℤ :=
  ((M[i.val]?.getD #[])[j.val]?.getD top)

def matrixOfFn {B : ℕ} (f : Fin B → Fin B → ℤ) : Array (Array ℤ) :=
  Array.ofFn fun i : Fin B => Array.ofFn fun j : Fin B => f i j

theorem matrixOfFn_get {B : ℕ} (top : ℤ) (f : Fin B → Fin B → ℤ) (i j : Fin B) :
    matrixGet top (matrixOfFn f) i j = f i j := by
  simp [matrixGet, matrixOfFn, i.isLt, j.isLt]

def relax {B : ℕ} (top : ℤ) (M : Array (Array ℤ)) (k : Fin B) : Array (Array ℤ) :=
  matrixOfFn fun i j => min (matrixGet top M i j)
    (matrixGet top M i k + matrixGet top M k j)

def closeFrom (B : ℕ) (fallback : ℤ) (matrix : Array (Array ℤ)) : Array (Array ℤ) :=
  (List.finRange B).foldl (relax fallback) matrix

@[noinline] def run {B : ℕ} (top : ℤ) (edges : List Edge) : Array (Array ℤ) :=
  closeFrom B top (matrixOfFn (B := B) fun i j => baseWeight top edges i.val j.val)

noncomputable section

theorem edgeFold_sound (edges : List Edge) (angle : ℕ → ℝ) (i j : ℕ) (acc : ℤ)
    (hacc : angle j-angle i ≤ (acc : ℝ))
    (hedges : ∀ e ∈ edges, angle e.target-angle e.source ≤ (e.weight : ℝ)) :
    angle j-angle i ≤ (edgeFold i j edges acc : ℝ) := by
  induction edges generalizing acc with
  | nil => simpa [edgeFold] using hacc
  | cons e es ih =>
      have he := hedges e (by simp)
      have htail : ∀ e ∈ es, angle e.target-angle e.source ≤ (e.weight : ℝ) := by
        intro x hx
        exact hedges x (by simp [hx])
      simp only [edgeFold]
      apply ih _ ?_ htail
      by_cases h : e.source = i ∧ e.target = j
      · have hm : angle j-angle i ≤ (e.weight : ℝ) := by simpa [h.1,h.2] using he
        simp only [h.1,h.2,beq_self_eq_true,Bool.true_and,ite_true]
        by_cases hmin : acc ≤ e.weight
        · simpa [min_eq_left hmin] using hacc
        · simpa [min_eq_right (le_of_not_ge hmin)] using hm
      · have hb : (e.source == i && e.target == j) = false := by
          by_cases hs : e.source = i
          · have ht : e.target ≠ j := by tauto
            simp [hs,ht]
          · simp [hs]
        simp only [hb]
        exact hacc

/-- Close a matrix whose entries already bound differences of the same real vector. -/
theorem closeFrom_sound {B : ℕ} (fallback : ℤ) (matrix : Array (Array ℤ)) (angle : ℕ → ℝ)
    (hbase : ∀ i j : Fin B, angle j.val-angle i.val ≤ (matrixGet fallback matrix i j : ℝ)) :
    ∀ i j : Fin B,
      angle j.val-angle i.val ≤ (matrixGet fallback (closeFrom B fallback matrix) i j : ℝ) := by
  let Sound := fun (M : Array (Array ℤ)) =>
    ∀ i j : Fin B, angle j.val-angle i.val ≤ (matrixGet fallback M i j : ℝ)
  have hrelax : ∀ M : Array (Array ℤ), Sound M → ∀ k : Fin B, Sound (relax fallback M k) := by
    intro M hM k i j
    rw [relax, matrixOfFn_get]
    by_cases h : matrixGet fallback M i j ≤ matrixGet fallback M i k + matrixGet fallback M k j
    · simpa [min_eq_left h] using hM i j
    · have hs : angle j.val-angle i.val ≤
          ((matrixGet fallback M i k + matrixGet fallback M k j : ℤ) : ℝ) := by
        have h₁ := hM i k
        have h₂ := hM k j
        push_cast
        linarith
      simpa [min_eq_right (le_of_not_ge h)] using hs
  have hlist : ∀ (ks : List (Fin B)) (M : Array (Array ℤ)),
      Sound M → Sound (ks.foldl (relax fallback) M) := by
    intro ks
    induction ks with
    | nil => intro M hM; simpa using hM
    | cons k ks ih =>
        intro M hM
        simp only [List.foldl_cons]
        exact ih _ (hrelax M hM k)
  exact hlist (List.finRange B) matrix hbase

/-- The closure is sound without assuming that the external edge producer
has found shortest paths or that the continuous system is feasible. -/
theorem sound {B : ℕ} (top : ℤ) (edges : List Edge) (angle : ℕ → ℝ)
    (hbox : ∀ i j : Fin B, angle j.val-angle i.val ≤ (top : ℝ))
    (hedges : ∀ e ∈ edges, angle e.target-angle e.source ≤ (e.weight : ℝ)) :
    ∀ i j : Fin B, angle j.val-angle i.val ≤ (matrixGet top (run (B := B) top edges) i j : ℝ) := by
  apply closeFrom_sound
  intro i j
  rw [matrixOfFn_get]
  apply edgeFold_sound edges angle i.val j.val
  · by_cases he : i = j
    · subst j
      simp
    · have hev : i.val ≠ j.val := fun h => he (Fin.ext h)
      simp only [hev, ite_false]
      exact hbox i j
  · exact hedges

end
end DiskCovering.Exact.Root.IntegerDifferenceClosure
