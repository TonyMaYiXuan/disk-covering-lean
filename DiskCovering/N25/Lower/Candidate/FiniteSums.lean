module

public import Mathlib.Tactic

@[expose] public section

/-! Indexed accumulation with a proved pointwise specification. This avoids
rescanning every raw Fourier term once for each of the 7,381 output modes. -/
namespace DiskCovering.N25.Lower.Candidate.FiniteSums

open scoped BigOperators

variable {A I : Type*} [AddCommMonoid A] [Inhabited A]

def addAt {n : ℕ} (a : Array A) (i : Fin n) (v : A) : Array A :=
  a.set! i.val (a[i.val]! + v)

theorem addAt_size {n : ℕ} (a : Array A) (i : Fin n) (v : A) :
    (addAt a i v).size = a.size := by simp [addAt]

theorem addAt_get {n : ℕ} (a : Array A) (i j : Fin n) (v : A) (ha : a.size = n) :
    (addAt a i v)[j.val]! = a[j.val]! + if i = j then v else 0 := by
  unfold addAt
  by_cases hij : i = j
  · subst j
    rw [Array.getElem!_set!_self a i.val _ (by simp [ha])]
    simp
  · rw [Array.getElem!_set!_ne a i.val j.val _ (fun h => hij (Fin.ext h))]
    simp [hij]

def accumulate {n : ℕ} (xs : List I) (index : I → Fin n) (value : I → A) : Array A :=
  xs.foldl (fun a i => addAt a (index i) (value i)) (Array.replicate n 0)

private theorem fold_get {n : ℕ} (xs : List I) (index : I → Fin n) (value : I → A)
    (a : Array A) (ha : a.size = n) (j : Fin n) :
    (xs.foldl (fun a i => addAt a (index i) (value i)) a)[j.val]! =
      a[j.val]! + (xs.map (fun i => if index i = j then value i else 0)).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    rw [ih _ (by simpa only [addAt_size] using ha), addAt_get _ _ _ _ ha]
    ac_rfl

theorem accumulate_get {n : ℕ} (xs : List I) (index : I → Fin n) (value : I → A)
    (j : Fin n) :
    (accumulate xs index value)[j.val]! =
      (xs.map (fun i => if index i = j then value i else 0)).sum := by
  unfold accumulate
  rw [fold_get _ _ _ _ (by simp)]
  simp [j.isLt]

theorem accumulate_finite {n : ℕ} [Fintype I] [DecidableEq I]
    (xs : List I) (hnd : xs.Nodup) (hall : xs.toFinset = Finset.univ)
    (index : I → Fin n) (value : I → A) (j : Fin n) :
    (accumulate xs index value)[j.val]! =
      ∑ i : I, if index i = j then value i else 0 := by
  rw [accumulate_get]
  rw [← hall, ← List.sum_toFinset _ hnd]

/-- Omitting zero-valued events preserves every accumulated entry. -/
theorem accumulate_filter_get {n : ℕ} (xs : List I) (p : I → Prop) [DecidablePred p]
    (index : I → Fin n) (value : I → A) (hz : ∀ i, ¬ p i → value i = 0)
    (j : Fin n) :
    (accumulate (xs.filter (fun i => decide (p i))) index value)[j.val]! =
      (accumulate xs index value)[j.val]! := by
  rw [accumulate_get,accumulate_get]
  induction xs with
  | nil => simp
  | cons i xs ih =>
    by_cases hp : p i
    · simp [hp,ih]
    · simp [hp,hz i hp,ih]

end DiskCovering.N25.Lower.Candidate.FiniteSums
