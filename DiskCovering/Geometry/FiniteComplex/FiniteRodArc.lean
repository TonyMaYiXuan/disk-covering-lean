module

public import DiskCovering.Geometry.Basic.CoverStability
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle

@[expose] public section

/-! Finite rod paths and the short branch of a unit-circle chord.

The statements are independent of the number of disks, the combinatorial
type, and the origin chosen for the angle lift. The estimates use the
triangle inequality, monotonicity of sine on the short branch, and
telescoping along a finite path.
-/

namespace DiskCovering.Geometry.FiniteComplex.FiniteRodArc
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi

noncomputable section

theorem rodPath_distance (p : ℕ → Point) (n : ℕ) (ρ : ℝ)
    (hrod : ∀ i < n, length (vsub (p (i + 1)) (p i)) ≤ ρ) :
    length (vsub (p n) (p 0)) ≤ (n : ℝ) * ρ := by
  induction n with
  | zero => simp [length, vsub, sqNorm]
  | succ n ih =>
      have hprev := ih (fun i hi => hrod i (by omega))
      have hstep := hrod n (by omega)
      have htri := length_vsub_triangle (p (n + 1)) (p n) (p 0)
      push_cast
      nlinarith

/-- A bounded vertex family and its consecutive rod bounds give the same
chord bound as a path presented as a function on natural indices. -/
theorem fin_rodPath_distance {n : ℕ} (p : Fin (n + 1) → Point) (ρ : ℝ)
    (hrod : ∀ i : Fin n, length (vsub (p i.castSucc) (p i.succ)) ≤ ρ) :
    length (vsub (p 0) (p (Fin.last n))) ≤ (n : ℝ) * ρ := by
  let point (i : ℕ) := if h : i < n + 1 then p ⟨i, h⟩ else p 0
  have steps (i : ℕ) (hi : i < n) : length (vsub (point (i + 1)) (point i)) ≤ ρ := by
    let j : Fin n := ⟨i, hi⟩
    have first : point i = p j.castSucc := by
      simp only [point, dite_eq_left (by omega : i < n + 1)]
      rfl
    have next : point (i + 1) = p j.succ := by
      simp only [point, dite_eq_left (by omega : i + 1 < n + 1)]
      rfl
    rw [length_vsub_swap, first, next]
    exact hrod j
  have first : point 0 = p 0 := by
    simp only [point, dite_eq_left (Nat.zero_lt_succ n)]
    exact congrArg p (Fin.ext (by simp))
  have last : point n = p (Fin.last n) := by
    simp only [point, dite_eq_left (Nat.lt_succ_self n)]
    rfl
  have chord := rodPath_distance point n ρ steps
  rw [first, last] at chord
  rw [length_vsub_swap]
  exact chord

/-- A path represented as a list has exactly `length - 1` rod steps.
The first and last nodes are part of the statement, so a default value
used by a finite decoder cannot silently supply an endpoint. -/
theorem list_path_distance (z : ℕ → Point) (ρ : ℝ) (path : List ℕ)
    (s t : ℕ) (hfirst : path.head? = some s) (hlast : path.getLast? = some t)
    (hrod : ∀ e ∈ path.zip path.tail, length (vsub (z e.1) (z e.2)) ≤ ρ) :
    length (vsub (z s) (z t)) ≤ ((path.length - 1 : ℕ) : ℝ) * ρ := by
  induction path generalizing s t with
  | nil => simp at hfirst
  | cons a as ih =>
      have ha : a = s := by simpa using hfirst
      subst s
      cases as with
      | nil =>
          have ht : a = t := by simpa using hlast
          subst t
          simp [length, vsub, sqNorm]
      | cons b bs =>
          have htail : (b :: bs).getLast? = some t := by simpa using hlast
          have hab : length (vsub (z a) (z b)) ≤ ρ :=
            hrod (a, b) (by simp)
          have hrest := ih b t (by rfl) htail (by
            intro e he
            exact hrod e (by simpa using (List.mem_cons_of_mem (a, b) he)))
          have htri := length_vsub_triangle (z a) (z b) (z t)
          simp only [List.length_cons, Nat.add_sub_cancel] at hrest ⊢
          push_cast
          nlinarith

/-- A chord below the `c` chord cannot have its forward arc in `[c, 1-c]`.
The upper-branch exclusion is an explicit geometric hypothesis. -/
theorem shortArc_of_sine (c δ : ℝ) (hc0 : 0 ≤ c) (_hc2 : c ≤ 1 / 2)
    (_hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1) (hbranch : δ < 1 - c)
    (hsin : Real.sin (Real.pi * δ) < Real.sin (Real.pi * c)) : δ < c := by
  by_contra hn
  have hcδ : c ≤ δ := le_of_not_gt hn
  by_cases hhalf : δ ≤ 1 / 2
  · have hm := Real.sin_le_sin_of_le_of_le_pi_div_two
      (x := Real.pi * c) (y := Real.pi * δ) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    linarith
  · have hcother : c ≤ 1 - δ := by linarith
    have hother : 1 - δ ≤ 1 / 2 := by linarith
    have hm := Real.sin_le_sin_of_le_of_le_pi_div_two
      (x := Real.pi * c) (y := Real.pi * (1 - δ)) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have he : Real.pi * (1 - δ) = Real.pi - Real.pi * δ := by ring
    rw [he, Real.sin_pi_sub] at hm
    linarith

theorem chord_sine_le {u v bound : ℝ} (hδ0 : 0 ≤ v - u) (hδ1 : v - u ≤ 1)
    (hchord : length (vsub (boundaryPoint u) (boundaryPoint v)) ≤ bound) :
    2 * Real.sin (Real.pi * (v - u)) ≤ bound := by
  let δ := v - u
  have hs0 : 0 ≤ Real.sin (Real.pi * δ) :=
    Real.sin_nonneg_of_mem_Icc ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have hsquared : length (vsub (boundaryPoint u) (boundaryPoint v)) ^ 2 =
      4 * (Real.sin (Real.pi * δ)) ^ 2 := by
    rw [length_sq]
    change sqDist (boundaryPoint u) (boundaryPoint v) = _
    have h := boundaryPoint_chord_sq u v
    have he : u - v = -δ := by dsimp [δ]; ring
    rw [he, mul_neg, Real.sin_neg] at h
    nlinarith
  have hlen0 := length_nonneg (vsub (boundaryPoint u) (boundaryPoint v))
  have hsinLen : 2 * Real.sin (Real.pi * δ) ≤
      length (vsub (boundaryPoint u) (boundaryPoint v)) := by nlinarith
  exact hsinLen.trans hchord

theorem shortArc_of_rod_length (n : ℕ) (U c ρ u v : ℝ)
    (hc0 : 0 ≤ c) (hc2 : c ≤ 1 / 2) (hρ : ρ ≤ U)
    (hδ0 : 0 ≤ v - u) (hδ1 : v - u ≤ 1) (hbranch : v - u < 1 - c)
    (hrod : length (vsub (boundaryPoint u) (boundaryPoint v)) ≤ n * ρ)
    (hmargin : (n : ℝ) * U < 2 * Real.sin (Real.pi * c)) : v - u < c := by
  have hρ' : (n : ℝ) * ρ ≤ (n : ℝ) * U :=
    mul_le_mul_of_nonneg_left hρ (by positivity)
  have hlen := chord_sine_le hδ0 hδ1 hrod
  have hsin : Real.sin (Real.pi * (v - u)) < Real.sin (Real.pi * c) := by linarith
  exact shortArc_of_sine c (v - u) hc0 hc2 hδ0 hδ1 hbranch hsin

theorem gap_chain_upper (u : ℕ → ℝ) (B : ℕ) (A : ℝ)
    (hgap : ∀ i < B, u (i + 1) - u i ≤ A)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ B) :
    u j - u i ≤ ((j - i : ℕ) : ℝ) * A := by
  have hsum : (∑ k ∈ Finset.range (j - i), (u (i + k + 1) - u (i + k))) =
      u j - u i := by
    have h := Finset.sum_range_sub (fun k => u (i + k)) (j - i)
    simpa [Nat.add_assoc, Nat.add_sub_of_le hij] using h
  have hle : (∑ k ∈ Finset.range (j - i), (u (i + k + 1) - u (i + k))) ≤
      ∑ _k ∈ Finset.range (j - i), A := by
    apply Finset.sum_le_sum
    intro k hk
    exact hgap (i + k) (by have := Finset.mem_range.mp hk; omega)
  rw [hsum] at hle
  simpa using hle

theorem lift_forward_upper (u : ℕ → ℝ) (B : ℕ) (A : ℝ)
    (hB : 0 < B) (hclose : u B = u 0 + 1)
    (hgap : ∀ i < B, u (i + 1) - u i ≤ A)
    (i j : ℕ) (hi : i < B) (hj : j < B) :
    u j - u i + (if j < i then 1 else 0) ≤
      (((j + B - i) % B : ℕ) : ℝ) * A := by
  by_cases hji : j < i
  · have hfirst := gap_chain_upper u B A hgap i B (by omega) (by omega)
    have hlast := gap_chain_upper u B A hgap 0 j (by omega) (by omega)
    have hmod : (j + B - i) % B = B - i + j := by
      have he : j + B - i = B - i + j := by omega
      rw [he, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, Nat.cast_add]
    simp only [hji, ite_true]
    simp only [Nat.sub_zero] at hlast
    rw [hclose] at hfirst
    nlinarith
  · have hij : i ≤ j := le_of_not_gt hji
    have hchain := gap_chain_upper u B A hgap i j hij (by omega)
    have hmod : (j + B - i) % B = j - i := by
      have he : j + B - i = B + (j - i) := by omega
      rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    simp only [hji, ite_false, add_zero]
    exact hchain

theorem lift_cyclic_gap (u : ℕ → ℝ) (B : ℕ) (A : ℝ)
    (hclose : u B = u 0 + 1)
    (hgap : ∀ i < B, u (i + 1) - u i ≤ A)
    (i : ℕ) (hi : i < B) :
    u ((i + 1) % B) - u i + (if (i + 1) % B = 0 then 1 else 0) ≤ A := by
  by_cases h : i + 1 < B
  · have hmod : (i + 1) % B = i + 1 := Nat.mod_eq_of_lt h
    rw [hmod]
    have hn : i + 1 ≠ 0 := by omega
    simp only [hn, ite_false, add_zero]
    exact hgap i hi
  · have he : i + 1 = B := by omega
    have hmod : (i + 1) % B = 0 := by rw [he, Nat.mod_self]
    rw [hmod]
    simp only [ite_true]
    have hh := hgap i hi
    rw [he, hclose] at hh
    linarith

end
end DiskCovering.Geometry.FiniteComplex.FiniteRodArc
