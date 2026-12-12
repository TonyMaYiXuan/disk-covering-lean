module

public import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFanFive
meta import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFanFive

@[expose] public section

/-!
Small literal combinatorial kernels used to bind the actual four/five-site
face family to the complete triangle slots.  The gates quantify over every
triangle ordering, every endpoint pair, and every absent/oriented state.
They contain no geometric classifier assumption.
-/

namespace DiskCovering.N15.Lower.Classification.InnerFanFinite

open Geometry.FiniteComplex.FiniteTriangleFan
open Function

def orientationState {n : ℕ} (canonical actual : Triangle n) : Fin 3 :=
  if edgeSign canonical actual.1 actual.2.1 = 1 then 1 else 2

def coeff {n m : ℕ} (ts : Fin m → Triangle n)
    (state : Fin m → Fin 3) (j : Fin m) (u v : Fin n) : ℤ :=
  orientation (state j) * edgeSign (ts j) u v

theorem orientationState_ne_zero {n : ℕ} (canonical actual : Triangle n) :
    orientationState canonical actual ≠ 0 := by
  unfold orientationState
  split <;> decide

theorem triangles4_orientation_match :
    ∀ (j : Fin 4) (t : Triangle 4) (u v : Fin 4),
      (vertices t).card = 3 → vertices (triangles4 j) = vertices t →
      orientation (orientationState (triangles4 j) t) * edgeSign (triangles4 j) u v =
        edgeSign t u v := by
  native_decide

theorem triangles5_orientation_match :
    ∀ (j : Fin 10) (t : Triangle 5) (u v : Fin 5),
      (vertices t).card = 3 → vertices (triangles5 j) = vertices t →
      orientation (orientationState (triangles5 j) t) * edgeSign (triangles5 j) u v =
        edgeSign t u v := by
  native_decide

theorem edgeSign_reverse {n : ℕ} (t : Triangle n)
    (ht : (vertices t).card = 3) (u v : Fin n) :
    edgeSign t v u = -edgeSign t u v := by
  classical
  have hab : t.1 ≠ t.2.1 := by
    intro h
    by_cases hbc : t.2.1 = t.2.2 <;> simp [vertices, h, hbc] at ht
  have hac : t.1 ≠ t.2.2 := by
    intro h
    by_cases hbc : t.2.1 = t.2.2 <;> simp [vertices, h, hbc] at ht
  have hbc : t.2.1 ≠ t.2.2 := by
    intro h
    simp [vertices,h,hac] at ht
  let P := (u = t.1 ∧ v = t.2.1) ∨ (u = t.2.1 ∧ v = t.2.2) ∨
    (u = t.2.2 ∧ v = t.1)
  let Q := (v = t.1 ∧ u = t.2.1) ∨ (v = t.2.1 ∧ u = t.2.2) ∨
    (v = t.2.2 ∧ u = t.1)
  have hdisj : ¬ (P ∧ Q) := by
    dsimp [P, Q]
    aesop
  change (if Q then 1 else if P then -1 else 0) =
    -(if P then 1 else if Q then -1 else 0)
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ] at hdisj ⊢

/-- Both directions are included in the count even when the slot carries
the reversed state.  Equal endpoints are excluded explicitly. -/
theorem triangles4_incidence_identity :
    ∀ (j : Fin 4) (s : Fin 3) (u v : Fin 4), u ≠ v →
      (if s ≠ 0 ∧ u ∈ vertices (triangles4 j) ∧ v ∈ vertices (triangles4 j)
        then (1 : ℕ) else 0) =
      (if orientation s * edgeSign (triangles4 j) u v = 1 then 1 else 0) +
        (if orientation s * edgeSign (triangles4 j) u v = -1 then 1 else 0) := by
  native_decide

theorem triangles5_incidence_identity :
    ∀ (j : Fin 10) (s : Fin 3) (u v : Fin 5), u ≠ v →
      (if s ≠ 0 ∧ u ∈ vertices (triangles5 j) ∧ v ∈ vertices (triangles5 j)
        then (1 : ℕ) else 0) =
      (if orientation s * edgeSign (triangles5 j) u v = 1 then 1 else 0) +
        (if orientation s * edgeSign (triangles5 j) u v = -1 then 1 else 0) := by
  native_decide

theorem coefficient_values {n : ℕ} (t : Triangle n) (s : Fin 3) (u v : Fin n) :
    orientation s * edgeSign t u v = -1 ∨
      orientation s * edgeSign t u v = 0 ∨
      orientation s * edgeSign t u v = 1 := by
  fin_cases s <;> unfold orientation edgeSign <;> split_ifs <;> norm_num

theorem coefficient_indicator_identity {n : ℕ}
    (t : Triangle n) (s : Fin 3) (u v : Fin n) :
    orientation s * edgeSign t u v =
      (if orientation s * edgeSign t u v = 1 then (1 : ℤ) else 0) -
        (if orientation s * edgeSign t u v = -1 then 1 else 0) := by
  rcases coefficient_values t s u v with h | h | h <;> simp [h]

def fanVertices {n : ℕ} (p : Fin n) (j : Fin (n - 2)) : Finset (Fin n) :=
  {p, (finRotate n)^[j.val + 1] p, (finRotate n)^[j.val + 2] p}

theorem fanVertices4_card : ∀ (p : Fin 4) (j : Fin (4 - 2)),
    (fanVertices p j).card = 3 := by decide +kernel

theorem fanVertices5_card : ∀ (p : Fin 5) (j : Fin (5 - 2)),
    (fanVertices p j).card = 3 := by decide +kernel

theorem fanVertices4_injective (p : Fin 4) :
    Function.Injective (fun j : Fin (4 - 2) => fanVertices p j) := by
  have h : ∀ p : Fin 4,
      Function.Injective (fun j : Fin (4 - 2) => fanVertices p j) := by decide +kernel
  exact h p

theorem fanVertices5_injective (p : Fin 5) :
    Function.Injective (fun j : Fin (5 - 2) => fanVertices p j) := by
  have h : ∀ p : Fin 5,
      Function.Injective (fun j : Fin (5 - 2) => fanVertices p j) := by decide +kernel
  exact h p

theorem signed_incidence_bounds {positive negative : ℕ}
    (hp : positive ≤ 1) (hn : negative ≤ 1) :
    positive + negative ≤ 2 ∧
      -(1 : ℤ) ≤ (positive : ℤ) - (negative : ℤ) ∧
      (positive : ℤ) - (negative : ℤ) ≤ 1 := by
  omega

end DiskCovering.N15.Lower.Classification.InnerFanFinite
