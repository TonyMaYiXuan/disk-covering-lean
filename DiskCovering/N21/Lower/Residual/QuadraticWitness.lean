module

public import DiskCovering.N21.Lower.Residual.Certificate
public import DiskCovering.Exact.Matrix.RationalLDL

@[expose] public section

/-! Pure rational quadratic identities. Products of actual nonnegative
facets and positive squares may both be used; all remaining coefficients
are checked entrywise. This includes a PSD principal block with a
nonnegative complement without importing a floating eigenvalue test. -/

namespace DiskCovering.N21.Lower.Residual.QuadraticWitness
open Energy.Graph (weightedEnergy)

open scoped BigOperators
open Energy.Analytic.QuadraticSimplex

structure Data (n f s : ℕ) where
  left : Fin f → Fin n → ℚ
  right : Fin f → Fin n → ℚ
  facetWeight : Fin f → ℚ
  vector : Fin s → Fin n → ℚ
  squareWeight : Fin s → ℚ

/-- An untrusted, cached producer of an LDL candidate. Its output is used
only after `check` verifies the full rational identity/inequality. Zero
pivots are harmless in the producer because division by zero cannot bypass
that final check. -/
structure LDLArray (n : ℕ) where
  lower : Array (Array ℚ)
  pivots : Array ℚ

def readLDL {n : ℕ} (s : LDLArray n) : Exact.Matrix.RationalLDL.State n where
  lower := Energy.Graph.IntervalMatrixPositive.matrixRead 0 s.lower
  pivots := fun i => s.pivots.getD i.val 0

def storeLDL {n : ℕ} (s : Exact.Matrix.RationalLDL.State n) : LDLArray n where
  lower := Energy.Graph.IntervalMatrixPositive.matrixData s.lower
  pivots := Array.ofFn s.pivots

theorem read_storeLDL {n : ℕ} (s : Exact.Matrix.RationalLDL.State n) :
    readLDL (storeLDL s) = s := by
  cases s with
  | mk lower pivots =>
      have hlower : (Energy.Graph.IntervalMatrixPositive.matrixRead 0
          (Energy.Graph.IntervalMatrixPositive.matrixData lower) : Fin n → Fin n → ℚ) = lower := by
        funext i j
        exact Energy.Graph.IntervalMatrixPositive.matrixRead_matrixData 0 lower i j
      have hpivots : (fun i : Fin n => (Array.ofFn pivots).getD i.val 0) = pivots := by
        funext i
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, i.isLt,
          dite_eq_left, Option.getD_some]
      simp only [readLDL, storeLDL, hlower, hpivots]

def cachedLDLArray {n : ℕ} (A : Array (Array ℚ)) : ℕ → LDLArray n
  | 0 => storeLDL Exact.Matrix.RationalLDL.initial
  | k + 1 =>
    let s := cachedLDLArray A k
    if hk : k < n then
      storeLDL (Exact.Matrix.RationalLDL.step (Energy.Graph.IntervalMatrixPositive.matrixRead 0 A)
        (readLDL s) ⟨k, hk⟩)
    else s

theorem cachedLDLArray_read {n : ℕ} (A : Array (Array ℚ)) (k : ℕ) :
    readLDL (cachedLDLArray (n := n) A k) =
      Exact.Matrix.RationalLDL.run (Energy.Graph.IntervalMatrixPositive.matrixRead 0 A) k := by
  induction k with
  | zero => exact read_storeLDL Exact.Matrix.RationalLDL.initial
  | succ k ih =>
      by_cases hk : k < n
      · simp only [cachedLDLArray, Exact.Matrix.RationalLDL.run, dite_eq_left hk, read_storeLDL, ih]
      · simp only [cachedLDLArray, Exact.Matrix.RationalLDL.run, dite_eq_right hk, ih]

def cachedLDL {n : ℕ} (A : Fin n → Fin n → ℚ) (k : ℕ) : Exact.Matrix.RationalLDL.State n :=
  readLDL (cachedLDLArray (Energy.Graph.IntervalMatrixPositive.matrixData A) k)

theorem cachedLDL_eq_run {n : ℕ} (A : Fin n → Fin n → ℚ) (k : ℕ) :
    cachedLDL A k = Exact.Matrix.RationalLDL.run A k := by
  simp only [cachedLDL, cachedLDLArray_read, DiskCovering.N21.Lower.Residual.Network.read_matrixData]

def principalWitness {n : ℕ} (R : Fin n → Fin n → ℚ) : Data n 0 n :=
  let entries := Energy.Graph.IntervalMatrixPositive.matrixData R
  let M : DiskCovering.N21.Lower.Residual.Network.Mat n := Energy.Graph.IntervalMatrixPositive.matrixRead 0 entries
  let active := Array.ofFn
    (fun i : Fin n => decide (∃ j, M i j < 0 ∨ M j i < 0))
  let P := Energy.Graph.IntervalMatrixPositive.matrixData
    (fun i j : Fin n =>
      if active.getD i.val false && active.getD j.val false then M i j else 0)
  let s : Exact.Matrix.RationalLDL.State n := readLDL (cachedLDLArray P n)
  { left := fun k => Fin.elim0 k
    right := fun k => Fin.elim0 k
    facetWeight := fun k => Fin.elim0 k
    vector := fun k i => s.lower i k
    squareWeight := s.pivots }

def matrix {n f s : ℕ} (w : Data n f s) (i j : Fin n) : ℚ :=
  (∑ k, w.facetWeight k *
    (w.left k i * w.right k j + w.right k i * w.left k j) / 2) +
  ∑ k, w.squareWeight k * (w.vector k i * w.vector k j)

def check {n f s : ℕ} (w : Data n f s)
    (M : Fin n → Fin n → ℚ) (target margin : ℚ) : Bool :=
  let entries := Energy.Graph.IntervalMatrixPositive.matrixData
    (fun i j => M i j - matrix w i j - target - margin)
  let R : DiskCovering.N21.Lower.Residual.Network.Mat n := Energy.Graph.IntervalMatrixPositive.matrixRead 0 entries
  decide (0 < margin ∧ (∀ k, 0 ≤ w.facetWeight k) ∧
    (∀ k, 0 ≤ w.squareWeight k) ∧ (∀ i j, 0 ≤ R i j))

theorem matrix_nonneg {n f s : ℕ} (w : Data n f s)
    (hf : ∀ k, 0 ≤ w.facetWeight k)
    (hsq : ∀ k, 0 ≤ w.squareWeight k)
    (x : Fin n → ℝ)
    (hl : ∀ k, 0 ≤ ∑ i, x i * (w.left k i : ℝ))
    (hr : ∀ k, 0 ≤ ∑ i, x i * (w.right k i : ℝ)) :
    0 ≤ average x (fun i j => (matrix w i j : ℝ)) := by
  have hfacet (k : Fin f) :
      0 ≤ average x (fun i j => (w.facetWeight k : ℝ) *
        ((w.left k i : ℝ) * (w.right k j : ℝ) +
         (w.right k i : ℝ) * (w.left k j : ℝ)) / 2) := by
    have heq : (fun i j => (w.facetWeight k : ℝ) *
        ((w.left k i : ℝ) * (w.right k j : ℝ) +
         (w.right k i : ℝ) * (w.left k j : ℝ)) / 2) =
      fun i j => ((w.facetWeight k : ℝ) / 2) *
        ((w.left k i : ℝ) * (w.right k j : ℝ)) +
        ((w.facetWeight k : ℝ) / 2) *
        ((w.right k i : ℝ) * (w.left k j : ℝ)) := by
      funext i j
      ring
    rw [heq, average_add, average_smul, average_smul,
      average_separated, average_separated]
    exact add_nonneg
      (mul_nonneg (div_nonneg (by exact_mod_cast hf k) (by norm_num))
        (mul_nonneg (hl k) (hr k)))
      (mul_nonneg (div_nonneg (by exact_mod_cast hf k) (by norm_num))
        (mul_nonneg (hr k) (hl k)))
  have hsquare (k : Fin s) :
      0 ≤ average x (fun i j => (w.squareWeight k : ℝ) *
        ((w.vector k i : ℝ) * (w.vector k j : ℝ))) := by
    rw [average_smul, average_separated]
    exact mul_nonneg (by exact_mod_cast hsq k) (mul_self_nonneg _)
  simp only [matrix, Rat.cast_add, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_div, Rat.cast_ofNat]
  rw [average_add, DiskCovering.N21.Lower.Residual.AngleEnergy.average_sum, DiskCovering.N21.Lower.Residual.AngleEnergy.average_sum]
  exact add_nonneg (Finset.sum_nonneg (fun k _ => hfacet k))
    (Finset.sum_nonneg (fun k _ => hsquare k))

theorem sound {n f s : ℕ} (w : Data n f s)
    (M : Fin n → Fin n → ℚ) (target margin : ℚ)
    (hc : check w M target margin = true)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hxs : ∑ i, x i = 1)
    (hl : ∀ k, 0 ≤ ∑ i, x i * (w.left k i : ℝ))
    (hr : ∀ k, 0 ≤ ∑ i, x i * (w.right k i : ℝ)) :
    (target : ℝ) < average x (fun i j => (M i j : ℝ)) := by
  have h : 0 < margin ∧ (∀ k, 0 ≤ w.facetWeight k) ∧
      (∀ k, 0 ≤ w.squareWeight k) ∧
      (∀ i j, 0 ≤ M i j - matrix w i j - target - margin) := by
    simpa only [check, DiskCovering.N21.Lower.Residual.Network.read_matrixData,
      decide_eq_true_eq] using hc
  rcases h with ⟨hm, hf, hs, hR⟩
  have hle : average x (fun i j =>
      (matrix w i j : ℝ) + ((target + margin : ℚ) : ℝ)) ≤
      average x (fun i j => (M i j : ℝ)) := by
    apply average_mono x hx
    intro i j
    have hi := hR i j
    exact_mod_cast (by linarith : matrix w i j + (target + margin) ≤ M i j)
  rw [average_add, average_const x hxs] at hle
  have hnonneg := matrix_nonneg w hf hs x hl hr
  have hmargin : (0 : ℝ) < margin := by exact_mod_cast hm
  push_cast at hle
  linarith

/-- Replacement of the entrywise gate by an exact facet/SOS identity.
The graph check and actual angle check remain mandatory. -/
def certificateCheck {n a r p f s : ℕ} (c : Certificate n a r p)
    (w : Data a f s) : Bool :=
  DiskCovering.N21.Lower.Residual.Network.check (networkCertificate c) && DiskCovering.N21.Lower.Residual.AngleEnergy.checkTaylor c.angles &&
    check w (DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix c.angles) c.angles.target c.angles.margin

theorem certificate_sound {n a r p f s : ℕ} (c : Certificate n a r p)
    (w : Data a f s) (hc : certificateCheck c w = true)
    (x : Fin a → ℝ) (hx : ∀ i, 0 ≤ x i) (hxs : ∑ i, x i = 1)
    (hl : ∀ k, 0 ≤ ∑ i, x i * (w.left k i : ℝ))
    (hr : ∀ k, 0 ≤ ∑ i, x i * (w.right k i : ℝ))
    (z : Fin n → Point) (t : ℝ)
    (hanchor : ∀ k,
      sqDist (z (c.anchor (c.angles.pairs k).1))
        (z (c.anchor (c.angles.pairs k).2)) =
      sqDist (DiskCovering.N21.Lower.Residual.AngleEnergy.point c.angles x (c.angles.pairs k).1)
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point c.angles x (c.angles.pairs k).2))
    (hrods : ∀ k, sqDist (z (c.rods k).1) (z (c.rods k).2) ≤ t) :
    (c.angles.target : ℝ) < t := by
  obtain ⟨hab, hquadratic⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hnetwork, htaylor⟩ := Bool.and_eq_true_iff.mp hab
  have hupper := DiskCovering.N21.Lower.Residual.Network.sound (networkCertificate c) hnetwork z t hrods
  have hlower := (sound w _ _ _ hquadratic x hx hxs hl hr).trans_le
    (DiskCovering.N21.Lower.Residual.AngleEnergy.lower_bound c.angles htaylor x hx hxs)
  have hidentity :
      Energy.Graph.networkEnergy (DiskCovering.N21.Lower.Residual.Network.castMat (networkCertificate c).lower) z =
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
  rw [hidentity] at hupper
  exact hlower.trans_le hupper

end DiskCovering.N21.Lower.Residual.QuadraticWitness
