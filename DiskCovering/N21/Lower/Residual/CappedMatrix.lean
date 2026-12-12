module

public import DiskCovering.N21.Lower.Residual.Certificate
meta import DiskCovering.N21.Lower.Residual.Certificate

@[expose] public section

/-! Exact bilinear minimization on the B14 capped simplex.

The proof uses the three smallest coefficients of a linear functional.
It therefore proves the full capped-simplex implication without replacing
the continuous domain by samples. The finite vertex array has 1092 rows;
the ordering selected by the executable producer is independently checked.
-/

namespace DiskCovering.N21.Lower.Residual.CappedMatrix
open Energy.Graph (weightedEnergy)

open scoped BigOperators
open Energy.Analytic.QuadraticSimplex

def cap : ℚ := 84661117 / 185255638
def remainder : ℚ := 1 - 2 * cap

structure Triple where
  a : Fin 14
  b : Fin 14
  k : Fin 14
  deriving DecidableEq, Repr

def vertices : Array Triple :=
  ((List.finRange 14).flatMap fun a =>
    (List.finRange 14).flatMap fun b =>
      ((List.finRange 14).filter fun k =>
        decide (a < b ∧ k ≠ a ∧ k ≠ b)).map fun k => ⟨a,b,k⟩).toArray

def triple (v : Fin 1092) : Triple := vertices.getD v.val ⟨0,1,2⟩

def vertex (v : Fin 1092) (i : Fin 14) : ℚ :=
  (if i = (triple v).a then cap else 0) +
  (if i = (triple v).b then cap else 0) +
  (if i = (triple v).k then remainder else 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vertices_shape : vertices.size = 1092 ∧
    (∀ v : Fin 1092, (triple v).a < (triple v).b ∧
      (triple v).k ≠ (triple v).a ∧ (triple v).k ≠ (triple v).b) := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vertices_complete : ∀ a b k : Fin 14,
    a ≠ b → k ≠ a → k ≠ b →
    ∃ v : Fin 1092,
      ((triple v).a = a ∧ (triple v).b = b ∧ (triple v).k = k) ∨
      ((triple v).a = b ∧ (triple v).b = a ∧ (triple v).k = k) := by
  native_decide

theorem vertex_linear (v : Fin 1092) (y : Fin 14 → ℝ) :
    (∑ i, (vertex v i : ℝ) * y i) =
      (cap : ℝ) * (y (triple v).a + y (triple v).b) +
        (remainder : ℝ) * y (triple v).k := by
  have hcast (q : ℚ) (i j : Fin 14) :
      ((if i = j then q else 0 : ℚ) : ℝ) =
        (if i = j then (q : ℝ) else 0) := by
    split_ifs <;> norm_num
  simp only [vertex, Rat.cast_add, hcast,
    add_mul, Finset.sum_add_distrib]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The exact linear programming bound. The first two coordinates receive
the cap; the third receives all remaining mass. -/
theorem linear_bound (c : ℝ) (x y : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ c) (hs : ∑ i, x i = 1)
    (a b k : Fin 14) (hab : a ≠ b)
    (ha : y a ≤ y k) (hb : y b ≤ y k)
    (hrest : ∀ i, i ≠ a → i ≠ b → y k ≤ y i) :
    c * (y a + y b) + (1 - 2 * c) * y k ≤ ∑ i, x i * y i := by
  let f : Fin 14 → ℝ := fun i => y k +
    (if i = a then y a - y k else 0) +
    (if i = b then y b - y k else 0)
  have hf (i : Fin 14) : f i ≤ y i := by
    by_cases hia : i = a
    · subst i
      simp [f, hab]
    · by_cases hib : i = b
      · subst i
        simp [f, hia]
      · simpa [f, hia, hib] using hrest i hia hib
  have hsum : ∑ i, x i * f i =
      y k + x a * (y a - y k) + x b * (y b - y k) := by
    simp only [f, mul_add, Finset.sum_add_distrib]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ← Finset.sum_mul, hs, one_mul]
  have hmono : ∑ i, x i * f i ≤ ∑ i, x i * y i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i) (hx i))
  rw [hsum] at hmono
  have hpa := mul_nonneg (sub_nonneg.mpr (hc a)) (sub_nonneg.mpr ha)
  have hpb := mul_nonneg (sub_nonneg.mpr (hc b)) (sub_nonneg.mpr hb)
  nlinarith

theorem three_minima (y : Fin 14 → ℝ) :
    ∃ a b k : Fin 14, a ≠ b ∧ k ≠ a ∧ k ≠ b ∧
      y a ≤ y k ∧ y b ≤ y k ∧
      ∀ i, i ≠ a → i ≠ b → y k ≤ y i := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Fin 14)) y ⟨0, Finset.mem_univ _⟩
  have hB : (Finset.univ.erase a : Finset (Fin 14)).Nonempty := by
    apply Finset.card_pos.mp
    simp
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (Finset.univ.erase a) y hB
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hK : ((Finset.univ.erase a).erase b : Finset (Fin 14)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a)]
    norm_num
  obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image
    ((Finset.univ.erase a).erase b) y hK
  have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
  have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  refine ⟨a,b,k,hba.symm,hka,hkb,ha k (Finset.mem_univ k),
    hbmin k (Finset.mem_erase.mpr ⟨hka, Finset.mem_univ k⟩), ?_⟩
  intro i hia hib
  exact hkmin i (Finset.mem_erase.mpr
    ⟨hib, Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩⟩)

theorem linear_min_at_vertex (x y : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ (cap : ℝ))
    (hs : ∑ i, x i = 1) :
    ∃ v : Fin 1092, (∑ i, (vertex v i : ℝ) * y i) ≤ ∑ i, x i * y i := by
  obtain ⟨a,b,k,hab,hka,hkb,ha,hb,hr⟩ := three_minima y
  have h := linear_bound (cap : ℝ) x y hx hc hs a b k hab ha hb hr
  obtain ⟨v, hv | hv⟩ := vertices_complete a b k hab hka hkb
  · refine ⟨v, ?_⟩
    rw [vertex_linear, hv.1, hv.2.1, hv.2.2]
    simpa only [remainder, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat]
      using h
  · refine ⟨v, ?_⟩
    rw [vertex_linear, hv.1, hv.2.1, hv.2.2]
    simpa only [remainder, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat,
      add_comm] using h

/-- Sorting is only a producer. Its result is checked by finite rational
inequalities, so soundness never assumes that the sorting code is correct. -/
def smallest (f : Fin 14 → ℚ) : Triple :=
  let ordered := (List.finRange 14).mergeSort (fun i j => decide (f i ≤ f j))
  ⟨ordered.getD 0 0, ordered.getD 1 1, ordered.getD 2 2⟩

def minimumCheckAt (C : ℚ) (f : Fin 14 → ℚ) (bound : ℚ) : Bool :=
  let t := smallest f
  decide (t.a ≠ t.b ∧ t.k ≠ t.a ∧ t.k ≠ t.b ∧
    f t.a ≤ f t.k ∧ f t.b ≤ f t.k ∧
    (∀ i, i ≠ t.a → i ≠ t.b → f t.k ≤ f i) ∧
    bound ≤ C * (f t.a + f t.b) + (1 - 2 * C) * f t.k)

theorem minimumCheckAt_sound (C : ℚ) (f : Fin 14 → ℚ) (bound : ℚ)
    (h : minimumCheckAt C f bound = true) (x : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ (C : ℝ)) (hs : ∑ i, x i = 1) :
    (bound : ℝ) ≤ ∑ i, x i * (f i : ℝ) := by
  have ht : (smallest f).a ≠ (smallest f).b ∧
      (smallest f).k ≠ (smallest f).a ∧ (smallest f).k ≠ (smallest f).b ∧
      f (smallest f).a ≤ f (smallest f).k ∧
      f (smallest f).b ≤ f (smallest f).k ∧
      (∀ i, i ≠ (smallest f).a → i ≠ (smallest f).b → f (smallest f).k ≤ f i) ∧
      bound ≤ C * (f (smallest f).a + f (smallest f).b) +
        (1 - 2 * C) * f (smallest f).k := by
    simpa only [minimumCheckAt, decide_eq_true_eq] using h
  rcases ht with ⟨hab,_,_,ha,hb,hr,hval⟩
  have hl := linear_bound (C : ℝ) x (fun i => (f i : ℝ)) hx hc hs
    (smallest f).a (smallest f).b (smallest f).k hab
    (by exact_mod_cast ha) (by exact_mod_cast hb)
    (fun i hia hib => by exact_mod_cast hr i hia hib)
  have hv : (bound : ℝ) ≤ (C : ℝ) *
      ((f (smallest f).a : ℝ) + (f (smallest f).b : ℝ)) +
      (1 - 2 * (C : ℝ)) * (f (smallest f).k : ℝ) := by
    exact_mod_cast hval
  exact hv.trans hl

def minimumCheck (f : Fin 14 → ℚ) (bound : ℚ) : Bool := minimumCheckAt cap f bound

theorem minimumCheck_sound (f : Fin 14 → ℚ) (bound : ℚ)
    (h : minimumCheck f bound = true) (x : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ (cap : ℝ)) (hs : ∑ i, x i = 1) :
    (bound : ℝ) ≤ ∑ i, x i * (f i : ℝ) :=
  minimumCheckAt_sound cap f bound h x hx hc hs

def coefficients (M : Fin 14 → Fin 14 → ℚ) (v : Fin 1092) (j : Fin 14) : ℚ :=
  ∑ i, vertex v i * M i j

/-- Each capped-simplex vertex has exactly three nonzero coordinates.
The finite gate uses this formula instead of recomputing fourteen-term
sparse sums. It is shared by the seven-ring and six-wheel consumers. -/
def sparseCoefficients (M : Fin 14 → Fin 14 → ℚ) (v : Fin 1092)
    (j : Fin 14) : ℚ :=
  cap * (M (triple v).a j + M (triple v).b j) + remainder * M (triple v).k j

theorem sparseCoefficients_eq (M : Fin 14 → Fin 14 → ℚ) (v : Fin 1092) :
    sparseCoefficients M v = coefficients M v := by
  funext j
  simp only [sparseCoefficients, coefficients, vertex, add_mul, Finset.sum_add_distrib]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

def coefficientCheck (M : Fin 14 → Fin 14 → ℚ) (v : Fin 1092)
    (bound : ℚ) : Bool :=
  let values := Array.ofFn (sparseCoefficients M v)
  minimumCheck (fun i => values.getD i.val 0) bound

theorem coefficientCheck_eq (M : Fin 14 → Fin 14 → ℚ) (v : Fin 1092)
    (bound : ℚ) :
    coefficientCheck M v bound = minimumCheck (coefficients M v) bound := by
  have hread : (fun i : Fin 14 =>
      (Array.ofFn (sparseCoefficients M v)).getD i.val 0) = coefficients M v := by
    rw [sparseCoefficients_eq]
    funext i
    simp
  exact congrArg (fun f => minimumCheck f bound) hread

def check (M : Fin 14 → Fin 14 → ℚ) (target margin : ℚ) : Bool :=
  let entries := Energy.Graph.IntervalMatrixPositive.matrixData M
  let A : DiskCovering.N21.Lower.Residual.Network.Mat 14 := Energy.Graph.IntervalMatrixPositive.matrixRead 0 entries
  decide (0 < margin ∧
    ((∀ i j, target + margin ≤ A i j) ∨
      (∀ v : Fin 1092, coefficientCheck A v (target + margin) = true)))

theorem sound (M : Fin 14 → Fin 14 → ℚ) (target margin : ℚ)
    (h : check M target margin = true) (x : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ (cap : ℝ)) (hs : ∑ i, x i = 1) :
    (target : ℝ) < average x (fun i j => (M i j : ℝ)) := by
  have hh : 0 < margin ∧
      ((∀ i j, target + margin ≤ M i j) ∨
        (∀ v : Fin 1092, minimumCheck (coefficients M v) (target + margin) = true)) := by
    simpa only [check, DiskCovering.N21.Lower.Residual.Network.read_matrixData, coefficientCheck_eq,
      decide_eq_true_eq] using h
  have hm : (0 : ℝ) < margin := by exact_mod_cast hh.1
  have hgoal : ((target + margin : ℚ) : ℝ) ≤
      average x (fun i j => (M i j : ℝ)) := by
    rcases hh.2 with hentry | hvertex
    · rw [← average_const x hs (((target + margin : ℚ) : ℝ))]
      exact average_mono x hx _ _ (fun i j => by exact_mod_cast hentry i j)
    · obtain ⟨v,hv⟩ := linear_min_at_vertex x
        (fun i => ∑ j, x j * (M i j : ℝ)) hx hc hs
      have hlow := minimumCheck_sound (coefficients M v) (target + margin)
        (hvertex v) x hx hc hs
      have heq : (∑ j, x j * (coefficients M v j : ℝ)) =
          ∑ i, (vertex v i : ℝ) * (∑ j, x j * (M i j : ℝ)) := by
        simp only [coefficients, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [heq] at hlow
      have havg : (∑ i, x i * (∑ j, x j * (M i j : ℝ))) =
          average x (fun i j => (M i j : ℝ)) := by
        simp only [average, Finset.mul_sum, mul_assoc]
      exact (hlow.trans hv).trans_eq havg
  push_cast at hgoal
  linarith

def certificateCheck {n r p : ℕ} (c : Certificate n 14 r p) : Bool :=
  DiskCovering.N21.Lower.Residual.Network.check (networkCertificate c) && DiskCovering.N21.Lower.Residual.AngleEnergy.checkTaylor c.angles &&
    check (DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix c.angles) c.angles.target c.angles.margin

theorem certificate_sound {n r p : ℕ} (c : Certificate n 14 r p)
    (h : certificateCheck c = true) (x : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ (cap : ℝ)) (hs : ∑ i, x i = 1)
    (z : Fin n → Point) (t : ℝ)
    (hanchor : ∀ k,
      sqDist (z (c.anchor (c.angles.pairs k).1)) (z (c.anchor (c.angles.pairs k).2)) =
      sqDist (DiskCovering.N21.Lower.Residual.AngleEnergy.point c.angles x (c.angles.pairs k).1)
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point c.angles x (c.angles.pairs k).2))
    (hrods : ∀ k, sqDist (z (c.rods k).1) (z (c.rods k).2) ≤ t) :
    (c.angles.target : ℝ) < t := by
  obtain ⟨hab,hquadratic⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hnetwork,htaylor⟩ := Bool.and_eq_true_iff.mp hab
  have hupper := DiskCovering.N21.Lower.Residual.Network.sound (networkCertificate c) hnetwork z t hrods
  have hlower := (sound _ _ _ hquadratic x hx hc hs).trans_le
    (DiskCovering.N21.Lower.Residual.AngleEnergy.lower_bound c.angles htaylor x hx hs)
  have heq : Energy.Graph.networkEnergy (DiskCovering.N21.Lower.Residual.Network.castMat (networkCertificate c).lower) z =
      weightedEnergy c.angles.pairs (fun k => (c.angles.weights k : ℝ))
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point c.angles x) := by
    change Energy.Graph.networkEnergy
      (DiskCovering.N21.Lower.Residual.Network.castMat (DiskCovering.N21.Lower.Residual.Network.edgeMatrix (anchorPairs c) c.angles.weights)) z = _
    rw [DiskCovering.N21.Lower.Residual.Network.edgeMatrix_cast, Energy.Graph.networkEnergy_edgeNetwork]
    unfold weightedEnergy
    apply Finset.sum_congr rfl
    intro k _
    rw [show (anchorPairs c k).1 = c.anchor (c.angles.pairs k).1 from rfl,
      show (anchorPairs c k).2 = c.anchor (c.angles.pairs k).2 from rfl, hanchor k]
  rw [heq] at hupper
  exact hlower.trans_le hupper

end DiskCovering.N21.Lower.Residual.CappedMatrix
