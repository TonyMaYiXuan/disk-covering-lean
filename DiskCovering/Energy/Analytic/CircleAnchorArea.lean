module

public import DiskCovering.Geometry.Basic.Planar
public import DiskCovering.Energy.Graph.GraphSchurElimination
public import DiskCovering.Energy.Graph.GramDomination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! Area of an ordered unit-circle anchor cycle, with a lower bound from
closed angle gaps and an upper bound from a signed diagonal price. -/

namespace DiskCovering.Energy.Analytic.CircleAnchorArea
open Geometry.Basic (cross sqNorm)

open scoped BigOperators
open DiskCovering.Energy.Graph Graph.GramDomination

variable {b : ℕ}

noncomputable section

/-- The signed area uses the same order as the anchor edges of the certificate. -/
def area (next : Fin b → Fin b) (q : Fin b → Point) : ℝ :=
  (1 / 2) * ∑ i, cross (q i) (q (next i))

theorem area_eq_sin (next : Fin b → Fin b) (θ g : Fin b → ℝ)
    (q : Fin b → Point) (hq : ∀ i, q i = (Real.cos (θ i), Real.sin (θ i)))
    (hgap : ∀ i, Real.sin (θ (next i) - θ i) = Real.sin (g i)) :
    area next q = (1 / 2) * ∑ i, Real.sin (g i) := by
  unfold area
  apply congrArg ((1 / 2 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [hq i, hq (next i), ← hgap i, Real.sin_sub]
  unfold cross
  ring

private theorem cube_deficit {x cap : ℝ} (hx : 0 ≤ x) (hxc : x ≤ cap) :
    (3 / 4) * cap^2 * |x - (if x ≤ cap / 2 then 0 else cap)| ≤
      cap^2 * x - x^3 := by
  have hc : 0 ≤ cap := hx.trans hxc
  split_ifs with h
  · rw [sub_zero, abs_of_nonneg hx]
    have hp : 0 ≤ (cap / 2 - x) * (cap / 2 + x) := by positivity
    nlinarith [mul_nonneg hx hp]
  · rw [abs_of_nonpos (sub_nonpos.mpr hxc)]
    have hl : 0 ≤ x - cap / 2 := sub_nonneg.mpr (le_of_not_ge h)
    have hp : 0 ≤ (x - cap / 2) * (x + 3 * cap / 2) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hxc) hp]

/-- A cubic sine lower bound improved by the distance of the total gap to the
nearest possible sum of endpoint gaps. Works at zero and at both box ends. -/
theorem sineArea_lower (g : Fin b → ℝ) {cap total δ : ℝ} (k : ℕ)
    (hc : 0 ≤ cap) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ cap)
    (hs : ∑ i, g i = total)
    (hl : (k : ℝ) * cap + δ ≤ total)
    (hu : total + δ ≤ ((k + 1 : ℕ) : ℝ) * cap) :
    (total * (1 - cap^2 / 6)) / 2 + cap^2 * δ / 16 ≤
      (1 / 2) * ∑ i, Real.sin (g i) := by
  let large := Finset.univ.filter (fun i : Fin b => ¬g i ≤ cap / 2)
  let e : Fin b → ℝ := fun i => if g i ≤ cap / 2 then 0 else cap
  have he : ∑ i, e i = (large.card : ℝ) * cap := by
    have h : (∑ i ∈ large, cap) = ∑ i : Fin b, e i := by
      simp only [large, Finset.sum_filter, e]
      exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> simp_all)
    rw [← h]
    simp
  have hd : δ ≤ ∑ i, |g i - e i| := by
    have hsum := Finset.abs_sum_le_sum_abs (fun i => g i - e i) Finset.univ
    rw [Finset.sum_sub_distrib, hs, he] at hsum
    refine le_trans ?_ hsum
    by_cases h : large.card ≤ k
    · have ht : (large.card : ℝ) * cap ≤ (k : ℝ) * cap :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h) hc
      exact (by linarith : δ ≤ total - (large.card : ℝ) * cap).trans (le_abs_self _)
    · have ht : ((k + 1 : ℕ) : ℝ) * cap ≤ (large.card : ℝ) * cap :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge h)) hc
      exact (by linarith : δ ≤ -(total - (large.card : ℝ) * cap)).trans (neg_le_abs _)
  have hdef : (3 / 4) * cap^2 * δ ≤ cap^2 * total - ∑ i, g i ^ 3 := by
    calc
      _ ≤ (3 / 4) * cap^2 * ∑ i, |g i - e i| :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ _ := by
        rw [Finset.mul_sum, ← hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum (fun i _ => cube_deficit (hg i).1 (hg i).2)
  have ht : total - (∑ i, g i ^ 3) / 6 ≤ ∑ i, Real.sin (g i) := by
    calc
      _ = ∑ i, (g i - g i ^ 3 / 6) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, hs]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => Real.sin_ge_sub_cube (hg i).1)
  linarith

private theorem sin_pair_cap_le {x y c : ℝ}
    (hx0 : 0 ≤ x) (hxc : x ≤ c) (hy0 : 0 ≤ y) (hyc : y ≤ c) (hcpi : c ≤ Real.pi) :
    Real.sin c + Real.sin (x + y - c) ≤ Real.sin x + Real.sin y := by
  have hsum (m d : ℝ) : Real.sin (m + d) + Real.sin (m - d) =
      2 * Real.sin m * Real.cos d := by
    rw [Real.sin_add, Real.sin_sub]
    ring
  have hcos (a u : ℝ) : Real.cos (a - u) - Real.cos (a + u) =
      2 * Real.sin a * Real.sin u := by
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hxy : Real.sin x + Real.sin y =
      2 * Real.sin ((x + y) / 2) * Real.cos ((x - y) / 2) := by
    rw [congrArg Real.sin (by ring : x = (x + y) / 2 + (x - y) / 2),
        congrArg Real.sin (by ring : y = (x + y) / 2 - (x - y) / 2)]
    exact hsum ((x + y) / 2) ((x - y) / 2)
  have hcs : Real.sin c + Real.sin (x + y - c) =
      2 * Real.sin ((x + y) / 2) * Real.cos (c - (x + y) / 2) := by
    rw [congrArg Real.sin (by ring : c = (x + y) / 2 + (c - (x + y) / 2)),
        congrArg Real.sin (by ring : x + y - c = (x + y) / 2 - (c - (x + y) / 2))]
    exact hsum ((x + y) / 2) (c - (x + y) / 2)
  have hcd : Real.cos ((x - y) / 2) - Real.cos (c - (x + y) / 2) =
      2 * Real.sin ((c - y) / 2) * Real.sin ((c - x) / 2) := by
    rw [congrArg Real.cos (by ring : (x - y) / 2 = (c - y) / 2 - (c - x) / 2),
        congrArg Real.cos (by ring : c - (x + y) / 2 = (c - y) / 2 + (c - x) / 2)]
    exact hcos ((c - y) / 2) ((c - x) / 2)
  have hdiff : Real.sin x + Real.sin y - (Real.sin c + Real.sin (x + y - c)) =
      4 * Real.sin ((x + y) / 2) * Real.sin ((c - y) / 2) * Real.sin ((c - x) / 2) := by
    rw [hxy, hcs]
    calc
      2 * Real.sin ((x + y) / 2) * Real.cos ((x - y) / 2) -
          2 * Real.sin ((x + y) / 2) * Real.cos (c - (x + y) / 2) =
        2 * Real.sin ((x + y) / 2) *
          (Real.cos ((x - y) / 2) - Real.cos (c - (x + y) / 2)) := by ring
      _ = 4 * Real.sin ((x + y) / 2) * Real.sin ((c - y) / 2) * Real.sin ((c - x) / 2) := by
        rw [hcd]
        ring
  have hs1 : 0 ≤ Real.sin ((x + y) / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hs2 : 0 ≤ Real.sin ((c - y) / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hs3 : 0 ≤ Real.sin ((c - x) / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hprod : 0 ≤ 4 * Real.sin ((x + y) / 2) * Real.sin ((c - y) / 2) *
      Real.sin ((c - x) / 2) := by positivity
  linarith

private theorem list_sin_sum_lower (xs : List ℝ) {cap : ℝ}
    (hc : 0 < cap) (hcpi : cap ≤ Real.pi)
    (hxs : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ cap) :
    ∀ k : ℕ, (k : ℝ) * cap ≤ xs.sum → xs.sum ≤ ((k + 1 : ℕ) : ℝ) * cap →
      (k : ℝ) * Real.sin cap + Real.sin (xs.sum - (k : ℝ) * cap) ≤
        (xs.map Real.sin).sum := by
  induction xs with
  | nil =>
      intro k hl _
      simp only [List.sum_nil, List.map_nil] at hl ⊢
      have hk0 : k = 0 := by
        by_contra hne
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        nlinarith
      subst hk0
      simp
  | cons x tail ih =>
      intro k hl hu
      have hx : 0 ≤ x ∧ x ≤ cap := hxs x (by simp)
      have htail : ∀ z ∈ tail, 0 ≤ z ∧ z ≤ cap :=
        fun z hz => hxs z (by simp [hz])
      have htail_nonneg : 0 ≤ tail.sum :=
        List.sum_nonneg (fun z hz => (htail z hz).1)
      simp only [List.sum_cons, List.map_cons] at hl hu ⊢
      by_cases hkt : (k : ℝ) * cap ≤ tail.sum
      · have htu : tail.sum ≤ ((k + 1 : ℕ) : ℝ) * cap := by linarith [hx.1]
        have hih := ih htail k hkt htu
        let r := tail.sum - (k : ℝ) * cap
        have hr0 : 0 ≤ r := by dsimp [r]; linarith
        have hxr_cap : x + r ≤ cap := by
          dsimp [r]
          push_cast at hu
          linarith
        have hstep := sin_pair_cap_le hx.1 (by linarith : x ≤ x + r)
          hr0 (by linarith [hx.1] : r ≤ x + r) (hxr_cap.trans hcpi)
        have hzero : Real.sin (x + r - (x + r)) = 0 := by simp
        have harg : x + tail.sum - (k : ℝ) * cap = x + r := by dsimp [r]; ring
        rw [harg]
        linarith [hih, hstep, hzero]
      · have hk_ne : k ≠ 0 := by
          intro hk0
          subst hk0
          simp at hkt
          linarith
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
        have hml : (m : ℝ) * cap ≤ tail.sum := by
          push_cast at hl
          linarith [hx.2]
        have hmu : tail.sum ≤ ((m + 1 : ℕ) : ℝ) * cap := le_of_not_ge hkt
        have hih := ih htail m hml hmu
        let r := tail.sum - (m : ℝ) * cap
        have hr0 : 0 ≤ r := by dsimp [r]; linarith
        have hrc : r ≤ cap := by
          dsimp [r]
          push_cast at hmu
          linarith
        have hstep := sin_pair_cap_le hx.1 hx.2 hr0 hrc hcpi
        have harg : x + tail.sum - ((m + 1 : ℕ) : ℝ) * cap = x + r - cap := by
          dsimp [r]
          push_cast
          ring
        have hmul : ((m + 1 : ℕ) : ℝ) * Real.sin cap =
            (m : ℝ) * Real.sin cap + Real.sin cap := by
          push_cast
          ring
        rw [harg, hmul]
        linarith [hih, hstep]

/-- Exact concave endpoint-extremum lower bound for `∑ i, sin (g i)` on
`[0, cap]^b` with `cap ≤ π`: at least `k` full-cap gaps and one remainder gap
`total - k * cap`. -/
theorem sineSum_lower_concave (g : Fin b → ℝ) {cap total : ℝ} (k : ℕ)
    (hc : 0 ≤ cap) (hcpi : cap ≤ Real.pi) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ cap)
    (hs : ∑ i, g i = total)
    (hl : (k : ℝ) * cap ≤ total)
    (hu : total ≤ ((k + 1 : ℕ) : ℝ) * cap) :
    (k : ℝ) * Real.sin cap + Real.sin (total - (k : ℝ) * cap) ≤
      ∑ i, Real.sin (g i) := by
  rcases eq_or_lt_of_le hc with rfl | hcap
  · have hg0 : ∀ i, g i = 0 := fun i => le_antisymm (hg i).2 (hg i).1
    have htot : total = 0 := by
      rw [← hs]
      exact Finset.sum_eq_zero (fun i _ => hg0 i)
    subst htot
    simp [hg0]
  · let xs : List ℝ := (List.finRange b).map g
    have hxs : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ cap := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact hg i
    have hsum_xs : xs.sum = total := by
      rw [← hs, Fin.sum_univ_def]
    have hsin_xs : (xs.map Real.sin).sum = ∑ i, Real.sin (g i) := by
      dsimp [xs]
      rw [List.map_map, ← Fin.sum_univ_def]
      rfl
    have h := list_sin_sum_lower xs hcap hcpi hxs k
      (by simpa only [hsum_xs] using hl) (by simpa only [hsum_xs] using hu)
    simpa only [hsum_xs, hsin_xs] using h

/-- Concave endpoint-extremum lower bound for the circle-anchor sine area
`(1 / 2) * ∑ i, sin (g i)` on `[0, cap]^b` with `cap ≤ π`. -/
theorem sineArea_lower_concave (g : Fin b → ℝ) {cap total : ℝ} (k : ℕ)
    (hc : 0 ≤ cap) (hcpi : cap ≤ Real.pi) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ cap)
    (hs : ∑ i, g i = total)
    (hl : (k : ℝ) * cap ≤ total)
    (hu : total ≤ ((k + 1 : ℕ) : ℝ) * cap) :
    ((k : ℝ) * Real.sin cap + Real.sin (total - (k : ℝ) * cap)) / 2 ≤
      (1 / 2) * ∑ i, Real.sin (g i) := by
  have h := sineSum_lower_concave g k hc hcpi hg hs hl hu
  linarith

/-- Full-circle (`total = 2 * π`) corollary of `sineArea_lower_concave`. -/
theorem sineArea_lower_two_pi_concave (g : Fin b → ℝ) {cap : ℝ} (k : ℕ)
    (hc : 0 ≤ cap) (hcpi : cap ≤ Real.pi) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ cap)
    (hs : ∑ i, g i = 2 * Real.pi)
    (hl : (k : ℝ) * cap ≤ 2 * Real.pi)
    (hu : 2 * Real.pi ≤ ((k + 1 : ℕ) : ℝ) * cap) :
    ((k : ℝ) * Real.sin cap + Real.sin (2 * Real.pi - (k : ℝ) * cap)) / 2 ≤
      (1 / 2) * ∑ i, Real.sin (g i) :=
  sineArea_lower_concave g k hc hcpi hg hs hl hu

/-- Restrict a terminal response to the actual anchors once all other
rows and columns are zero. -/
theorem restrict_response {n : ℕ} (anchor : Fin b ↪ Fin n)
    (W : Fin n → Fin n → ℝ) (z : Fin n → Point)
    (hsupport : ∀ i j, (i ∉ Set.range anchor ∨ j ∉ Set.range anchor) → W i j = 0) :
    networkEnergy W z =
      networkEnergy (fun i j => W (anchor i) (anchor j)) (z ∘ anchor) := by
  classical
  let I := Finset.univ.map anchor
  have hsum (f : Fin n → ℝ) (hf : ∀ i, i ∉ Set.range anchor → f i = 0) :
      ∑ i, f i = ∑ i : Fin b, f (anchor i) := by
    rw [← Finset.sum_map]
    symm
    apply Finset.sum_subset (Finset.subset_univ I)
    intro i _ hi
    apply hf
    rintro ⟨k, rfl⟩
    exact hi (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  unfold networkEnergy
  congr 1
  rw [hsum (fun i => ∑ j, W i j * sqDist (z i) (z j)) (by
    intro i hi
    exact Finset.sum_eq_zero (fun j _ => by rw [hsupport i j (Or.inl hi), zero_mul]))]
  exact Finset.sum_congr rfl (fun i _ =>
    hsum _ (fun j hj => by rw [hsupport (anchor i) j (Or.inr hj), zero_mul]))

private theorem laplacian_quad (W : Fin b → Fin b → ℝ)
    (hsym : ∀ i j, W i j = W j i) (x : Fin b → ℝ) :
    (∑ i, (∑ j, W i j) * x i^2) - ∑ i, ∑ j, W i j * x i * x j =
      (1 / 2) * ∑ i, ∑ j, W i j * (x i - x j)^2 := by
  have hswap : (∑ i, ∑ j, W i j * x j^2) = ∑ i, ∑ j, W i j * x i^2 := by
    rw [Finset.sum_comm]
    simp_rw [hsym]
  have hterm (i j : Fin b) : W i j * (x i - x j)^2 =
      W i j * x i^2 + W i j * x j^2 - 2 * (W i j * x i * x j) := by ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hswap, Finset.sum_mul]
  ring

end

/-- Realification of the anchor response minus oriented area, plus signed
prices. Coordinates are ordered as all first coordinates, then all second
coordinates. The scaling factor keeps integer Schur conductances exact. -/
def responseMatrix (next : Fin b → Fin b) (scale : ℚ)
    (W : Fin b → Fin b → ℚ) (price : Fin b → ℚ) :
    Fin (b+b) → Fin (b+b) → ℚ :=
  let diag := fun i j => (if i = j then (∑ k, W i k) + price i else 0) - W i j
  let off := fun i j =>
    (if next j = i then scale / 4 else 0) - (if next i = j then scale / 4 else 0)
  Fin.addCases (fun i => Fin.addCases (diag i) (off i))
    (fun i => Fin.addCases (fun j => off j i) (diag i))

noncomputable section

private theorem diag_form (W : Fin b → Fin b → ℚ) (price : Fin b → ℚ)
    (hW : ∀ i j, W i j = W j i) (x : Fin b → ℝ) :
    (∑ i, ∑ j, (((if i = j then (∑ k, W i k) + price i else 0) - W i j : ℚ) : ℝ) *
      x i * x j) =
      (1 / 2) * (∑ i, ∑ j, (W i j : ℝ) * (x i - x j)^2) +
        ∑ i, (price i : ℝ) * x i^2 := by
  have hdiag (i : Fin b) :
      (∑ j, (if i = j then ((∑ k, W i k) + price i : ℚ) else 0 : ℚ) •
        (x i * x j)) = (((∑ k, W i k) + price i : ℚ) : ℝ) * x i^2 := by
    rw [Finset.sum_eq_single i]
    · simp [Rat.smul_def, pow_two]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hdiag' (i : Fin b) :
      (∑ j, ((if i = j then ((∑ k, W i k) + price i : ℚ) else 0 : ℚ) : ℝ) *
        x i * x j) = (((∑ k, W i k) + price i : ℚ) : ℝ) * x i^2 := by
    simpa only [Rat.smul_def, mul_assoc] using hdiag i
  simp_rw [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, hdiag',
    Rat.cast_add, Rat.cast_sum, add_mul, Finset.sum_add_distrib]
  have h := laplacian_quad (fun i j => (W i j : ℝ))
    (fun i j => congrArg ((↑) : ℚ → ℝ) (hW i j)) x
  linarith

private theorem off_form (next : Fin b → Fin b) (scale : ℚ) (x y : Fin b → ℝ) :
    (∑ i, ∑ j, (((if next j = i then scale / 4 else 0) -
      (if next i = j then scale / 4 else 0) : ℚ) : ℝ) * x i * y j) =
      -(scale : ℝ) / 4 * ∑ i, (x i * y (next i) - y i * x (next i)) := by
  have hcollapse (u v : Fin b → ℝ) :
      (∑ i, ∑ j, ((if next i = j then scale / 4 else 0 : ℚ) : ℝ) * u i * v j) =
        (scale : ℝ) / 4 * ∑ i, u i * v (next i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (next i)]
    · simp [mul_assoc]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp_rw [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hcollapse, Finset.sum_comm (s := Finset.univ)]
  have he : (∑ i, ∑ j, ((if next i = j then scale / 4 else 0 : ℚ) : ℝ) * x j * y i) =
      ∑ i, ∑ j, ((if next i = j then scale / 4 else 0 : ℚ) : ℝ) * y i * x j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he, hcollapse]
  ring

theorem area_le_of_quad (next : Fin b → Fin b) (scale : ℚ)
    (W : Fin b → Fin b → ℚ) (price : Fin b → ℚ) (q : Fin b → Point)
    (hsym : ∀ i j, W i j = W j i) (hunit : ∀ i, sqNorm (q i) = 1)
    (hquad : ∀ x, 0 ≤ quad (fun i j => (responseMatrix next scale W price i j : ℝ)) x) :
    (scale : ℝ) * area next q ≤ networkEnergy (fun i j => (W i j : ℝ)) q +
      ∑ i, (price i : ℝ) := by
  let x : Fin b → ℝ := fun i => (q i).1
  let y : Fin b → ℝ := fun i => (q i).2
  have hn := hquad (Fin.addCases x y)
  unfold quad at hn
  simp only [Fin.sum_univ_add, responseMatrix, Fin.addCases_left, Fin.addCases_right,
    Finset.sum_add_distrib] at hn
  have hflip : (∑ i, ∑ j, (((if next i = j then scale / 4 else 0) -
      (if next j = i then scale / 4 else 0) : ℚ) : ℝ) * y i * x j) =
      ∑ i, ∑ j, (((if next j = i then scale / 4 else 0) -
      (if next i = j then scale / 4 else 0) : ℚ) : ℝ) * x i * y j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [diag_form W price hsym x, diag_form W price hsym y, hflip,
    off_form next scale x y] at hn
  have henergy : networkEnergy (fun i j => (W i j : ℝ)) q =
      (1 / 2) * (∑ i, ∑ j, (W i j : ℝ) * (x i - x j)^2) +
      (1 / 2) * (∑ i, ∑ j, (W i j : ℝ) * (y i - y j)^2) := by
    unfold networkEnergy
    change (1 / 2) * (∑ i, ∑ j, (W i j : ℝ) *
      ((x i - x j)^2 + (y i - y j)^2)) = _
    simp only [mul_add, Finset.sum_add_distrib]
  have hprice : (∑ i, (price i : ℝ) * x i^2) + ∑ i, (price i : ℝ) * y i^2 =
      ∑ i, (price i : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h : x i^2 + y i^2 = 1 := hunit i
    rw [← mul_add, h, mul_one]
  rw [henergy]
  unfold area
  change _ * ((1 / 2) * ∑ i, (x i * y (next i) - y i * x (next i))) ≤ _
  linarith


end
end DiskCovering.Energy.Analytic.CircleAnchorArea
