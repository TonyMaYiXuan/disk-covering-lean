module

public import DiskCovering.N21.Lower.Candidate.CappedSimplex
meta import DiskCovering.N21.Lower.Candidate.CappedSimplex

@[expose] public section

/-! The complete 13-arc cap domain and its actual 156 vertices.  The index is
an ordered pair consisting of the zero coordinate and the unique remainder
coordinate.  All other eleven coordinates are exactly the cap. -/

namespace DiskCovering.N21.Lower.Candidate.AngleDomain

open scoped BigOperators

abbrev capQ : ℚ := 8467 / 100000
abbrev remainderQ : ℚ := 6863 / 100000
abbrev cap : ℝ := (capQ : ℝ)
abbrev remainder : ℝ := (remainderQ : ℝ)

def zeroIndex (k : Fin 156) : Fin 13 := ⟨k.val / 12, by omega⟩
def remainderIndex (k : Fin 156) : Fin 13 :=
  ⟨if k.val % 12 < k.val / 12 then k.val % 12 else k.val % 12 + 1, by
    split <;> omega⟩

def pointQ (k : Fin 156) (i : Fin 13) : ℚ :=
  if i = zeroIndex k then 0 else
  if i = remainderIndex k then remainderQ else capQ

noncomputable def point (k : Fin 156) (i : Fin 13) : ℝ :=
  if i = zeroIndex k then 0 else
  if i = remainderIndex k then remainder else cap

/-- The check binds every 11-cap-coordinate set with its remainder coordinate
to the actual table, and independently checks all table points and distinctness.
No floating-point trigonometry or opaque oracle is involved. -/
def check : Bool := decide (
  (∀ k : Fin 156, zeroIndex k ≠ remainderIndex k) ∧
  Function.Injective (fun k : Fin 156 => (zeroIndex k, remainderIndex k)) ∧
  (∀ k : Fin 156, (∑ i : Fin 13, pointQ k i) = 1 ∧
    ∀ i : Fin 13, 0 ≤ pointQ k i ∧ pointQ k i ≤ capQ) ∧
  (∀ s : Finset (Fin 13), s.card = 11 → ∀ j : Fin 13, j ∉ s →
    ∃ k : Fin 156, j = remainderIndex k ∧
      ∀ i : Fin 13, i ∈ s ↔ i ≠ zeroIndex k ∧ i ≠ remainderIndex k))

theorem actual_check : check = true := by native_decide

theorem zero_ne_remainder (k : Fin 156) : zeroIndex k ≠ remainderIndex k := by
  have H := of_decide_eq_true actual_check
  exact H.1 k

theorem table_complete (s : Finset (Fin 13)) (hs : s.card = 11)
    (j : Fin 13) (hj : j ∉ s) :
    ∃ k : Fin 156, j = remainderIndex k ∧
      ∀ i : Fin 13, i ∈ s ↔ i ≠ zeroIndex k ∧ i ≠ remainderIndex k := by
  have H := of_decide_eq_true actual_check
  exact H.2.2.2 s hs j hj

@[simp] theorem cast_pointQ (k : Fin 156) (i : Fin 13) :
    (pointQ k i : ℝ) = point k i := by
  by_cases hz : i = zeroIndex k
  · simp only [pointQ, point, ite_eq_left hz, Rat.cast_zero]
  · by_cases hr : i = remainderIndex k
    · simp only [pointQ, point, ite_eq_right hz, ite_eq_left hr]
    · simp only [pointQ, point, ite_eq_right hz, ite_eq_right hr]

theorem point_in_domain (k : Fin 156) :
    (∀ i : Fin 13, 0 ≤ point k i ∧ point k i ≤ cap) ∧
      ∑ i : Fin 13, point k i = 1 := by
  have H := of_decide_eq_true actual_check
  have hk := H.2.2.1 k
  constructor
  · intro i
    have hh := hk.2 i
    constructor
    · have h : (0 : ℝ) ≤ (pointQ k i : ℝ) := by exact_mod_cast hh.1
      simpa only [cast_pointQ] using h
    · have h : (pointQ k i : ℝ) ≤ (capQ : ℝ) := by exact_mod_cast hh.2
      simpa only [cast_pointQ] using h
  · have hh := congrArg (fun q : ℚ => (q : ℝ)) hk.1
    push_cast at hh
    simpa only [cast_pointQ] using hh

private theorem vertex_is_table (s : Finset (Fin 13)) (hs : s.card = 11)
    (j : Fin 13) (hj : j ∉ s) :
    ∃ k : Fin 156, DiskCovering.N21.Lower.Candidate.CappedSimplex.vertex cap 1 11 s j = point k := by
  obtain ⟨k, hjk, hmem⟩ := table_complete s hs j hj
  refine ⟨k, ?_⟩
  have hr : (1 : ℝ) - (11 : ℝ) * cap = remainder := by norm_num
  funext i
  change (if i ∈ s then cap else if i = j then 1 - (11 : ℝ) * cap else 0) = point k i
  by_cases his : i ∈ s
  · have hi := (hmem i).mp his
    rw [ite_eq_left his]
    simp only [point, ite_eq_right hi.1, ite_eq_right hi.2]
  · rw [ite_eq_right his]
    by_cases hiz : i = zeroIndex k
    · have hij : i ≠ j := by
        rw [hjk, hiz]
        exact zero_ne_remainder k
      rw [ite_eq_right hij]
      simp only [point, ite_eq_left hiz]
    · have hir : i = remainderIndex k := by
        by_contra h
        exact his ((hmem i).mpr ⟨hiz, h⟩)
      have hij : i = j := hir.trans hjk.symm
      rw [ite_eq_left hij, hr]
      simp only [point, ite_eq_right hiz, ite_eq_left hir]

/-- Actual 156-point closure for any convex-combination-stable property. -/
theorem induction (P : (Fin 13 → ℝ) → Prop)
    (merge : ∀ x y, P x → P y → ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 → P (fun i => a * x i + b * y i))
    (hver : ∀ k : Fin 156, P (point k))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ cap)
    (hs : ∑ i, x i = 1) : P x := by
  apply DiskCovering.N21.Lower.Candidate.CappedSimplex.induction_explicit cap 1 11 (by norm_num)
    (by norm_num) (by norm_num) P merge
  · intro s j hsize hjs
    obtain ⟨k, hk⟩ := vertex_is_table s hsize j hjs
    rw [hk]
    exact hver k
  · exact hx
  · exact hs

/-- In particular, the full responsibility-arc cap is exactly contained in the
convex hull of the concrete 156-point table used by the Hessian checker. -/
theorem mem_convexHull (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ cap) (hs : ∑ i, x i = 1) :
    x ∈ convexHull ℝ (Set.range point) := by
  apply induction (fun x => x ∈ convexHull ℝ (Set.range point))
  · intro x y hx hy a b ha hb hab
    have hm := (convex_convexHull ℝ (Set.range point)) hx hy ha hb hab
    have he : a • x + b • y = fun i => a * x i + b * y i := by
      funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [he] at hm
    exact hm
  · intro k
    exact subset_convexHull ℝ (Set.range point) ⟨k, rfl⟩
  · exact hx
  · exact hs

end DiskCovering.N21.Lower.Candidate.AngleDomain
