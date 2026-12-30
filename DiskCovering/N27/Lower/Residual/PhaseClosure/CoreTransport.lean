module

public import DiskCovering.Exact.Certificate.TwoDeepGraph

@[expose] public section

/-!
Transport the enumerated two-deep incidence catalogue to the ORIGINAL central catalogue.

The finite checker proves only equality of labelled graphs (possibly after
ONE global deep swap), or the adjacent-(4,4) obstruction.  Neither actual
graph completeness nor the geometric (4,4) exclusion is manufactured here.
The Python reconstruction provides the concrete arrays and every original
catalogue key.  The local kernel must evaluate these same checks.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport

open Exact.Certificate.TwoDeepGraph

def swapped {k : ℕ} (flip : Bool) (d : Data k) : Data k :=
  if flip then d.swap else d

def adjacentFourFour {k : ℕ} (d : Data k) : Prop :=
  d.joined = true ∧ leftDegree d = 4 ∧ rightDegree d = 4

instance {k : ℕ} (d : Data k) : Decidable (adjacentFourFour d) := by
  unfold adjacentFourFour
  infer_instance

def same {k : ℕ} (a b : Data k) : Bool :=
  decide ((∀ i j, a.shell i j = b.shell i j) ∧
    (∀ i, a.left i = b.left i) ∧ (∀ i, a.right i = b.right i) ∧
    a.joined = b.joined)

theorem same_sound {k : ℕ} {a b : Data k} (h : same a b = true) : a = b := by
  obtain ⟨hs, hl, hr, hj⟩ := of_decide_eq_true h
  apply Data.ext
  · exact funext (fun i => funext (hs i))
  · exact funext hl
  · exact funext hr
  · exact hj

structure Target (m : ℕ) where
  original : Fin m
  flip : Bool
  deriving DecidableEq

def rowCheck {k n m : ℕ} (wide : Fin n → Data k) (original : Fin m → Data k)
    (transport : Fin n → Option (Target m)) (i : Fin n) : Bool :=
  match transport i with
  | none => decide (adjacentFourFour (wide i))
  | some t => same (wide i) (swapped t.flip (original t.original))

theorem row_sound {k n m : ℕ} (wide : Fin n → Data k) (original : Fin m → Data k)
    (transport : Fin n → Option (Target m)) (i : Fin n)
    (hcheck : rowCheck wide original transport i = true)
    (hactual : ¬ adjacentFourFour (wide i)) :
    ∃ t : Target m, wide i = swapped t.flip (original t.original) := by
  cases ht : transport i with
  | none =>
    rw [rowCheck, ht] at hcheck
    exact False.elim (hactual (of_decide_eq_true hcheck))
  | some t =>
    rw [rowCheck, ht] at hcheck
    exact ⟨t, same_sound hcheck⟩

/-- The same physical-label map is precomposed once with this permutation.
Owner and shell labels are fixed; only the two deep labels are exchanged. -/
def deepPermutation (k : ℕ) : Fin (k+2) ≃ Fin (k+2) :=
  Equiv.swap (Fin.natAdd k (0 : Fin 2)) (Fin.natAdd k (1 : Fin 2))

/-- Shell labels and both deep labels use the SAME `Fin.addCases`
encoding as `Data.adj`; these identities expose the physical permutation. -/
@[simp] theorem deepPermutation_shell {k : ℕ} (i : Fin k) :
    deepPermutation k (i.castAdd 2) = i.castAdd 2 := by
  have hzero : i.castAdd 2 ≠ Fin.natAdd k (0 : Fin 2) := by
    intro he
    have hv := congrArg Fin.val he
    change i.val = k at hv
    have hi := i.isLt
    omega
  have hone : i.castAdd 2 ≠ Fin.natAdd k (1 : Fin 2) := by
    intro he
    have hv := congrArg Fin.val he
    change i.val = k+1 at hv
    have hi := i.isLt
    omega
  simp [deepPermutation, Equiv.swap_apply_def,
    hzero, hone]

@[simp] theorem deepPermutation_zero (k : ℕ) :
    deepPermutation k (Fin.natAdd k (0 : Fin 2)) =
      Fin.natAdd k (1 : Fin 2) := by
  simp [deepPermutation]

@[simp] theorem deepPermutation_one (k : ℕ) :
    deepPermutation k (Fin.natAdd k (1 : Fin 2)) =
      Fin.natAdd k (0 : Fin 2) := by
  simp [deepPermutation]

@[simp] theorem deepPermutation_twice (k : ℕ) (u : Fin (k+2)) :
    deepPermutation k (deepPermutation k u) = u := by
  exact Equiv.swap_apply_self _ _ u

/-- Swapping the two deep incidence columns is precisely a global
permutation of BOTH endpoints of every edge. It is not a per-face choice. -/
theorem swap_adj {k : ℕ} (d : Data k) (u v : Fin (k+2)) :
    d.swap.adj u v = d.adj (deepPermutation k u) (deepPermutation k v) := by
  refine Fin.addCases ?_ ?_ u
  · intro a
    refine Fin.addCases ?_ ?_ v
    · intro b
      simp [Exact.Certificate.TwoDeepGraph.Data.adj, Exact.Certificate.TwoDeepGraph.Data.swap]
    · intro b
      fin_cases b <;> simp [Exact.Certificate.TwoDeepGraph.Data.adj, Exact.Certificate.TwoDeepGraph.Data.swap]
  · intro a
    refine Fin.addCases ?_ ?_ v
    · intro b
      fin_cases a <;> simp [Exact.Certificate.TwoDeepGraph.Data.adj, Exact.Certificate.TwoDeepGraph.Data.swap]
    · intro b
      fin_cases a <;> fin_cases b <;> simp [Exact.Certificate.TwoDeepGraph.Data.adj, Exact.Certificate.TwoDeepGraph.Data.swap]

/-- The original row's single recorded Boolean controls one permutation. -/
def labelPermutation (k : ℕ) (flip : Bool) : Fin (k+2) ≃ Fin (k+2) :=
  if flip then deepPermutation k else Equiv.refl _

@[simp] theorem labelPermutation_shell {k : ℕ} (flip : Bool) (i : Fin k) :
    labelPermutation k flip (i.castAdd 2) = i.castAdd 2 := by
  cases flip <;> simp [labelPermutation]

@[simp] theorem labelPermutation_twice (k : ℕ) (flip : Bool)
    (u : Fin (k+2)) : labelPermutation k flip (labelPermutation k flip u) = u := by
  cases flip <;> simp [labelPermutation]

theorem swapped_adj {k : ℕ} (flip : Bool) (d : Data k) (u v : Fin (k+2)) :
    (swapped flip d).adj u v =
      d.adj (labelPermutation k flip u) (labelPermutation k flip v) := by
  cases flip with
  | false => rfl
  | true => exact swap_adj d u v

@[simp] theorem swapped_twice {k : ℕ} (flip : Bool) (d : Data k) :
    swapped flip (swapped flip d) = d := by
  cases flip <;> cases d <;> rfl

/-- The useful direction for consuming an ORIGINAL source with the wide
row's actual realization: precompose that realization ONCE by this map. -/
theorem original_adj_after_relabel {k : ℕ} (flip : Bool) (d : Data k)
    (u v : Fin (k+2)) :
    (swapped flip d).adj (labelPermutation k flip u) (labelPermutation k flip v) =
      d.adj u v := by
  rw [swapped_adj, labelPermutation_twice, labelPermutation_twice]

/-- Extend the same map by the identity on a preceding owner block. The
numbering is exactly owner-prefix + shell-prefix + two-deep suffix. -/
def numberedPermutation (owners k : ℕ) (flip : Bool) :
    Fin (owners+(k+2)) → Fin (owners+(k+2)) :=
  Fin.addCases (fun i : Fin owners => i.castAdd (k+2))
    (fun j : Fin (k+2) => Fin.natAdd owners (labelPermutation k flip j))

@[simp] theorem numberedPermutation_owner (owners k : ℕ) (flip : Bool)
    (i : Fin owners) :
    numberedPermutation owners k flip (i.castAdd (k+2)) = i.castAdd (k+2) := by
  simp only [numberedPermutation, Fin.addCases_left]

@[simp] theorem numberedPermutation_inner (owners k : ℕ) (flip : Bool)
    (j : Fin (k+2)) :
    numberedPermutation owners k flip (Fin.natAdd owners j) =
      Fin.natAdd owners (labelPermutation k flip j) := by
  simp only [numberedPermutation, Fin.addCases_right]

@[simp] theorem numberedPermutation_shell (owners k : ℕ) (flip : Bool)
    (i : Fin k) :
    numberedPermutation owners k flip (Fin.natAdd owners (i.castAdd 2)) =
      Fin.natAdd owners (i.castAdd 2) := by
  simp only [numberedPermutation_inner, labelPermutation_shell]

@[simp] theorem numberedPermutation_twice (owners k : ℕ) (flip : Bool)
    (u : Fin (owners+(k+2))) :
    numberedPermutation owners k flip (numberedPermutation owners k flip u) = u := by
  refine Fin.addCases ?_ ?_ u
  · intro i
    simp only [numberedPermutation_owner]
  · intro j
    simp only [numberedPermutation_inner, labelPermutation_twice]

/-- The physical placement really is one function on ALL numbered sites;
applying the recorded relabelling twice recovers it pointwise. -/
theorem physical_map_twice {X : Type*} (owners k : ℕ) (flip : Bool)
    (physical : Fin (owners+(k+2)) → X) :
    (physical ∘ numberedPermutation owners k flip) ∘
        numberedPermutation owners k flip = physical := by
  funext u
  simp only [Function.comp_apply, numberedPermutation_twice]

/-- No new geometric assumption is hidden in the finite transport.
`wideComplete` comes from the complete two-deep incidence-domain theorem;
`noFourFour` must come from the actual shortest-cover replacement argument. -/
theorem complete_original {k n m : ℕ} (wide : Fin n → Data k)
    (original : Fin m → Data k) (transport : Fin n → Option (Target m))
    (checked : ∀ i, rowCheck wide original transport i = true)
    (d : Data k) (wideComplete : ∃ i, wide i = d)
    (noFourFour : ¬ adjacentFourFour d) :
    ∃ t : Target m, d = swapped t.flip (original t.original) := by
  obtain ⟨i, hi⟩ := wideComplete
  obtain ⟨t, ht⟩ := row_sound wide original transport i (checked i)
    (by simpa only [hi] using noFourFour)
  exact ⟨t, hi.symm.trans ht⟩


end DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport
