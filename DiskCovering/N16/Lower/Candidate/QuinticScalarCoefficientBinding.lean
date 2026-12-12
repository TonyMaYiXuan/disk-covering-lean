module

public import DiskCovering.N16.Lower.Candidate.QuinticScalarFastBinding
meta import DiskCovering.N16.Lower.Candidate.QuinticScalarFastBinding
public import DiskCovering.N16.Lower.Candidate.QuinticData
public import DiskCovering.Exact.Matrix.FiniteMatrixCertificate

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticScalarBinding

open DiskCovering.N16.Lower.Candidate.QuinticData
open Exact.Matrix.FiniteMatrixCertificate
open scoped BigOperators

def maskCount (mask : Nat) (row : Fin 5 → Nat) : Nat :=
  (List.finRange 5).foldl (fun total k =>
    total + if (mask / 2^(row k)) % 2 = 1 then 1 else 0) 0

def scalarCoefficientAt (row : Fin 5 → Nat) (m : ScalarMode) (e : Fin 54) : Int :=
  let p := Fin.ofNat 6 (maskCount m.positive row)
  let q := Fin.ofNat 6 (maskCount m.negative row)
  m.u e * cosTable m.radius p q +
    m.v e * sinTable m.radius p q + m.remainder e * tableScale

def scalarUpperAt (b : Fin 4368) (e : Fin 54) : Int :=
  ∑ m : Fin 67, scalarCoefficientAt (indexAt b) (scalarModes m) e

def scalarBoundCheckAt (b : Fin 4368) (e : Fin 54) : Bool :=
  decide (scalarUpperAt b e ≤ scalarBounds e)

def allScalarBoundsCheck : Bool :=
  allFin (fun p : Fin 4368 × Fin 54 => scalarBoundCheckAt p.1 p.2)

end DiskCovering.N16.Lower.Candidate.QuinticScalarBinding

namespace DiskCovering.N16.Lower.Candidate.QuinticScalarCoefficientBinding

open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding
open DiskCovering.N16.Lower.Candidate.QuinticScalarBinding
open DiskCovering.N16.Lower.Candidate.QuinticScalarFastBinding
open scoped BigOperators

/-! The optimized scalar loop is proved symbolically equal to the original
    finite mode sum, using only a 67-entry radius range check. -/

private def scalarRadiusCheck : Bool :=
  allFin (fun m : Fin 67 => decide ((intAt (scalarOffset + 165 * m.val)).toNat < 3))

private theorem scalarRadiusCheck_true : scalarRadiusCheck = true := by
  native_decide

private theorem scalar_radius_lt_three (m : Fin 67) :
    (intAt (scalarOffset + 165 * m.val)).toNat < 3 := by
  have h := (allFin_eq_true_iff
    (fun m : Fin 67 => (intAt (scalarOffset + 165 * m.val)).toNat < 3)).mp
    (by simpa [scalarRadiusCheck] using scalarRadiusCheck_true) m
  exact h

private theorem fastMaskCount_loop_step (mask b k total : Nat) (hk : k < 5) :
    fastMaskCount.loop mask b k total =
      fastMaskCount.loop mask b (k + 1)
        (total + if (mask / 2 ^ fastIndex b k) % 2 = 1 then 1 else 0) := by
  rw [fastMaskCount.loop, dite_eq_left hk]

private theorem fastMaskCount_loop_done (mask b total : Nat) :
    fastMaskCount.loop mask b 5 total = total := by
  rw [fastMaskCount.loop, dite_eq_right (by omega)]

private theorem fastMaskCount_unfold (mask b : Nat) :
    fastMaskCount mask b =
      (if (mask / 2 ^ fastIndex b 0) % 2 = 1 then 1 else 0) +
      (if (mask / 2 ^ fastIndex b 1) % 2 = 1 then 1 else 0) +
      (if (mask / 2 ^ fastIndex b 2) % 2 = 1 then 1 else 0) +
      (if (mask / 2 ^ fastIndex b 3) % 2 = 1 then 1 else 0) +
      (if (mask / 2 ^ fastIndex b 4) % 2 = 1 then 1 else 0) := by
  unfold fastMaskCount
  rw [fastMaskCount_loop_step _ _ 0 _ (by omega),
      fastMaskCount_loop_step _ _ 1 _ (by omega),
      fastMaskCount_loop_step _ _ 2 _ (by omega),
      fastMaskCount_loop_step _ _ 3 _ (by omega),
      fastMaskCount_loop_step _ _ 4 _ (by omega),
      fastMaskCount_loop_done]
  omega

private theorem fastMaskCount_eq_maskCount (mask : Nat) (b : Fin 4368) :
    fastMaskCount mask b.val = DiskCovering.N16.Lower.Candidate.QuinticScalarBinding.maskCount mask (indexAt b) := by
  rw [fastMaskCount_unfold]
  have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
  rw [DiskCovering.N16.Lower.Candidate.QuinticScalarBinding.maskCount, hfr]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
  rfl

private theorem fastMaskCount_lt_six (mask b : Nat) :
    fastMaskCount mask b < 6 := by
  rw [fastMaskCount_unfold]
  split_ifs <;> omega

private theorem scalarCoefficientFast_eq (b : Fin 4368) (m : Fin 67) (e : Fin 54) :
    scalarCoefficientFast b.val m.val e.val =
      scalarCoefficientAt (indexAt b) (scalarModes m) e := by
  unfold scalarCoefficientFast scalarCoefficientAt scalarModes scalarAt radiusAt
    cosTable sinTable natAt tableScale
  dsimp only
  have hr : (intAt (scalarOffset + 165 * m.val)).toNat < 3 := scalar_radius_lt_three m
  have hp : fastMaskCount (intAt (scalarOffset + 165 * m.val + 1)).toNat b.val < 6 :=
    fastMaskCount_lt_six _ _
  have hq : fastMaskCount (intAt (scalarOffset + 165 * m.val + 2)).toNat b.val < 6 :=
    fastMaskCount_lt_six _ _
  rw [← fastMaskCount_eq_maskCount _ b, ← fastMaskCount_eq_maskCount _ b]
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]

private theorem sum_range_succ_first (f : Nat → Int) (r : Nat) :
    (∑ t ∈ Finset.range (r + 1), f t) =
      f 0 + ∑ t ∈ Finset.range r, f (t + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [show r + 1 + 1 = (r + 1) + 1 by rfl, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      ac_rfl

private theorem scalarUpperFast_loop_eq (b e m : Nat) (total : Int) (hm : m ≤ 67) :
    scalarUpperFast.loop b e m total =
      total + ∑ t ∈ Finset.range (67 - m), scalarCoefficientFast b (m + t) e := by
  have aux : ∀ r, m + r = 67 →
      scalarUpperFast.loop b e m total =
        total + ∑ t ∈ Finset.range r, scalarCoefficientFast b (m + t) e := by
    intro r
    induction r generalizing m total with
    | zero =>
        intro hmr
        have hm' : m = 67 := by omega
        subst m
        rw [scalarUpperFast.loop, dite_eq_right (by omega)]
        simp
    | succ r ih =>
        intro hmr
        have hmlt : m < 67 := by omega
        rw [scalarUpperFast.loop, dite_eq_left hmlt]
        rw [ih (m + 1) (total + scalarCoefficientFast b m e) (by omega) (by omega)]
        have hsum :
            ∑ t ∈ Finset.range (r + 1), scalarCoefficientFast b (m + t) e =
              scalarCoefficientFast b m e +
                ∑ t ∈ Finset.range r, scalarCoefficientFast b (m + 1 + t) e := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (sum_range_succ_first (fun t => scalarCoefficientFast b (m + t) e) r)
        rw [hsum]
        ring
  exact aux (67 - m) (by omega)

theorem scalar_formula_binding (b : Fin 4368) (e : Fin 54) :
    scalarUpperFast b.val e.val = scalarUpperAt b e := by
  unfold scalarUpperFast scalarUpperAt
  rw [scalarUpperFast_loop_eq b.val e.val 0 0 (by omega)]
  simp only [Nat.sub_zero, zero_add]
  rw [← Fin.sum_univ_eq_sum_range (fun m : Nat => scalarCoefficientFast b.val m e.val) 67]
  apply Finset.sum_congr rfl
  intro m _
  exact scalarCoefficientFast_eq b m e

def scalarFormulaBindingCheck : Bool :=
  allFin (fun p : Fin 4368 × Fin 54 =>
    scalarUpperFast p.1.val p.2.val =
      scalarUpperAt p.1 p.2)

theorem scalarFormulaBindingCheck_true : scalarFormulaBindingCheck = true :=
  (allFin_eq_true_iff
    (fun p : Fin 4368 × Fin 54 =>
      scalarUpperFast p.1.val p.2.val = scalarUpperAt p.1 p.2)).mpr
    (fun p => scalar_formula_binding p.1 p.2)

end DiskCovering.N16.Lower.Candidate.QuinticScalarCoefficientBinding
