module

public import DiskCovering.N16.Lower.Candidate.QuinticPolarFinite
public import DiskCovering.N16.Lower.Candidate.QuinticScalarMaskFacts
public import DiskCovering.N16.Lower.Candidate.QuinticTupleIndex
public import DiskCovering.N16.Lower.Candidate.QuinticSemantics

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticScalarPolar

open DiskCovering.N16.Root

noncomputable section

open scoped BigOperators
open Energy.Simplex.QuinticSimplex
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticScalarFrequency
open DiskCovering.N16.Lower.Candidate.QuinticScalarBinding
open DiskCovering.N16.Lower.Candidate.QuinticSemantics
open DiskCovering.N16.Lower.Candidate.QuinticScalarMaskFacts
open DiskCovering.N16.Lower.Candidate.QuinticTableSemantics
open DiskCovering.N16.Lower.Candidate.QuinticPolarFinite
open DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding

abbrev TupleIndex := Fin 5
abbrev AnchorIndex := Fin 12
abbrev ScalarIndex := Fin 67

def plusCount (s : TupleIndex → Int) : Fin 6 :=
  Fin.ofNat 6 (∑ i : TupleIndex, if s i = 1 then 1 else 0)

def minusCount (s : TupleIndex → Int) : Fin 6 :=
  Fin.ofNat 6 (∑ i : TupleIndex, if s i = -1 then 1 else 0)

def elementaryReal (s : TupleIndex → ℝ) (k : Fin 6) : ℝ :=
  match k.val with
  | 0 => 1
  | 1 => s 0 + s 1 + s 2 + s 3 + s 4
  | 2 => s 0*s 1 + s 0*s 2 + s 0*s 3 + s 0*s 4 +
      s 1*s 2 + s 1*s 3 + s 1*s 4 + s 2*s 3 + s 2*s 4 + s 3*s 4
  | 3 => s 0*s 1*s 2 + s 0*s 1*s 3 + s 0*s 1*s 4 +
      s 0*s 2*s 3 + s 0*s 2*s 4 + s 0*s 3*s 4 +
      s 1*s 2*s 3 + s 1*s 2*s 4 + s 1*s 3*s 4 + s 2*s 3*s 4
  | 4 => s 0*s 1*s 2*s 3 + s 0*s 1*s 2*s 4 +
      s 0*s 1*s 3*s 4 + s 0*s 2*s 3*s 4 + s 1*s 2*s 3*s 4
  | 5 => s 0*s 1*s 2*s 3*s 4
  | _ => 0

def codeOfInt (z : Int) : Sign :=
  if z = -1 then 0 else if z = 0 then 1 else 2

theorem signInt_codeOfInt {z : Int}
    (hz : z = -1 ∨ z = 0 ∨ z = 1) :
    signInt (codeOfInt z) = z := by
  rcases hz with rfl | rfl | rfl <;> simp [codeOfInt, signInt]

theorem polar5_elementary (z : TupleIndex → ℝ) (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) :
    polar5 z c₀ c₁ c₂ c₃ c₄ c₅ 0 1 2 3 4 =
      c₀ + c₁ / 5 * elementaryReal z 1 +
        c₂ / 10 * elementaryReal z 2 +
        c₃ / 10 * elementaryReal z 3 +
        c₄ / 5 * elementaryReal z 4 + c₅ * elementaryReal z 5 := by
  simp [polar5, elementaryReal]
  ring

theorem elementaryReal_cast (s : TupleIndex → Sign) (k : Fin 6) :
    elementaryReal (fun i => (signInt (s i) : ℝ)) k =
      (elementaryInt (fun i => signInt (s i)) k : ℝ) := by
  fin_cases k <;> simp [elementaryReal, elementaryInt]

theorem polar5_sign_table (r : Fin 3) (s : TupleIndex → Int)
    (hs : ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1) (R a c : ℝ) :
    polar5 (fun i => (s i : ℝ) * R)
        (a * Real.cos c) (-a * Real.sin c)
        (-a * Real.cos c / 2) (a * Real.sin c / 6)
        (a * Real.cos c / 24) (-a * Real.sin c / 120) 0 1 2 3 4 =
      a * Real.cos c * tablePolynomial r (plusCount s) (minusCount s) 0 R -
        a * Real.sin c * tablePolynomial r (plusCount s) (minusCount s) 1 R := by
  let u : TupleIndex → Sign := fun i => codeOfInt (s i)
  have hu (i : TupleIndex) : signInt (u i) = s i := signInt_codeOfInt (hs i)
  have hp : plusCount s = Fin.ofNat 6 (plusNat (fun i => signInt (u i))) := by
    apply Fin.ext
    simp [plusCount, plusNat, hu]
  have hm : minusCount s = Fin.ofNat 6 (minusNat (fun i => signInt (u i))) := by
    apply Fin.ext
    simp [minusCount, minusNat, hu]
  have he (k : Fin 6) := elementary_table u k
  have hreal (k : Fin 6) :
      elementaryReal (fun i => (signInt (u i) : ℝ)) k =
        ((Nat.choose 5 k.val : ℚ) *
          averageCoefficient (plusNat (fun i => signInt (u i)))
            (minusNat (fun i => signInt (u i))) k.val : ℝ) *
          (Nat.factorial k.val : ℝ) := by
    rw [elementaryReal_cast]
    have hk := he k
    have hfac : (Nat.factorial k.val : ℚ) ≠ 0 := by positivity
    have hkq : (elementaryInt (fun i => signInt (u i)) k : ℚ) =
        (Nat.choose 5 k.val : ℚ) *
          averageCoefficient (plusNat (fun i => signInt (u i)))
            (minusNat (fun i => signInt (u i))) k.val *
          (Nat.factorial k.val : ℚ) := by
      calc
        (elementaryInt (fun i => signInt (u i)) k : ℚ) =
            ((elementaryInt (fun i => signInt (u i)) k : ℚ) /
              (Nat.factorial k.val : ℚ)) * (Nat.factorial k.val : ℚ) := by
                field_simp
        _ = _ := by rw [hk]
    exact_mod_cast hkq
  have hsr : (fun i => (s i : ℝ) * R) =
      fun i => (signInt (u i) : ℝ) * R := by
    funext i
    rw [hu i]
  have hscale (k : Fin 6) :
      elementaryReal (fun i => (signInt (u i) : ℝ) * R) k =
        elementaryReal (fun i => (signInt (u i) : ℝ)) k * R^k.val := by
    fin_cases k <;> simp [elementaryReal] <;> ring
  rw [hsr, polar5_elementary]
  rw [hscale 1, hscale 2, hscale 3, hscale 4, hscale 5]
  rw [hreal 1, hreal 2, hreal 3, hreal 4, hreal 5]
  rw [hp, hm]
  have hpNat : plusNat (fun i => signInt (u i)) ≤ 5 := by
    unfold plusNat
    calc
      (∑ i : TupleIndex, if signInt (u i) = 1 then 1 else 0) ≤
          ∑ _i : TupleIndex, (1 : Nat) := by
            apply Finset.sum_le_sum
            intro i hi
            split <;> simp
      _ = 5 := by simp
  have hmNat : minusNat (fun i => signInt (u i)) ≤ 5 := by
    unfold minusNat
    calc
      (∑ i : TupleIndex, if signInt (u i) = -1 then 1 else 0) ≤
          ∑ _i : TupleIndex, (1 : Nat) := by
            apply Finset.sum_le_sum
            intro i hi
            split <;> simp
      _ = 5 := by simp
  have hpNat6 : plusNat (fun i => signInt (u i)) < 6 := Nat.lt_succ_of_le hpNat
  have hmNat6 : minusNat (fun i => signInt (u i)) < 6 := Nat.lt_succ_of_le hmNat
  have havg0 : averageCoefficient (plusNat (fun i => signInt (u i)))
      (minusNat (fun i => signInt (u i))) 0 = 1 := by
    simp [averageCoefficient]
  simp [tablePolynomial, signedTableCoefficient, Finset.sum_range_succ,
    Nat.mod_eq_of_lt hpNat6, Nat.mod_eq_of_lt hmNat6, havg0]
  have hc2 : (Nat.choose 5 2 : ℝ) = 10 := by norm_num [Nat.choose]
  have hc3 : (Nat.choose 5 3 : ℝ) = 10 := by norm_num [Nat.choose]
  rw [hc2, hc3]
  ring

theorem scalarMaskCount_eq_matrix (mask : Nat) (row : TupleIndex → Nat) :
    DiskCovering.N16.Lower.Candidate.QuinticScalarBinding.maskCount mask row =
      DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding.maskCount mask row := by
  simp [DiskCovering.N16.Lower.Candidate.QuinticScalarBinding.maskCount,
    DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding.maskCount, List.finRange, List.foldl,
    Nat.add_assoc]

theorem matrix_maskCount_sum (mask : Nat) (row : TupleIndex → Nat) :
    DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding.maskCount mask row =
      ∑ i : TupleIndex, if (mask / 2^(row i)) % 2 = 1 then 1 else 0 := by
  simp only [Fin.sum_univ_succ]
  simp [DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding.maskCount, List.finRange,
    List.foldl, Nat.add_assoc]

theorem scalar_row_plusCount (m : ScalarIndex) (row : TupleIndex → AnchorIndex) :
    plusCount (fun t => scalarSign m (row t)) =
      scalarP (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
        (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex row)) (scalarModes m) := by
  let b := DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
    (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex row)
  apply Fin.ext
  change (∑ t : TupleIndex, if scalarSign m (row t) = 1 then 1 else 0) % 6 =
      DiskCovering.N16.Lower.Candidate.QuinticScalarBinding.maskCount (scalarModes m).positive
      (DiskCovering.N16.Lower.Candidate.QuinticData.indexAt b) % 6
  have hsum :
      (∑ t : TupleIndex, if scalarSign m (row t) = 1 then 1 else 0) =
        DiskCovering.N16.Lower.Candidate.QuinticScalarBinding.maskCount (scalarModes m).positive
          (DiskCovering.N16.Lower.Candidate.QuinticData.indexAt b) := by
    calc
      _ = DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding.maskCount (scalarModes m).positive
          (fun t => (row t).val) := by
            rw [matrix_maskCount_sum]
            apply Finset.sum_congr rfl
            intro t _
            simp [scalarSign_pos]
      _ = DiskCovering.N16.Lower.Candidate.QuinticScalarBinding.maskCount (scalarModes m).positive
          (fun t => (row t).val) := (scalarMaskCount_eq_matrix _ _).symm
      _ = DiskCovering.N16.Lower.Candidate.QuinticScalarBinding.maskCount (scalarModes m).positive
          (DiskCovering.N16.Lower.Candidate.QuinticData.indexAt b) := by
            rw [scalarMaskCount_eq_matrix, scalarMaskCount_eq_matrix]
            exact (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf_maskCount
              (scalarModes m).positive row).symm
  rw [hsum]

theorem scalar_row_minusCount (m : ScalarIndex) (row : TupleIndex → AnchorIndex) :
    minusCount (fun t => scalarSign m (row t)) =
      scalarQ (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
        (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex row)) (scalarModes m) := by
  let b := DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
    (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex row)
  apply Fin.ext
  change (∑ t : TupleIndex, if scalarSign m (row t) = -1 then 1 else 0) % 6 =
      DiskCovering.N16.Lower.Candidate.QuinticScalarBinding.maskCount (scalarModes m).negative
      (DiskCovering.N16.Lower.Candidate.QuinticData.indexAt b) % 6
  have hsum :
      (∑ t : TupleIndex, if scalarSign m (row t) = -1 then 1 else 0) =
        DiskCovering.N16.Lower.Candidate.QuinticScalarBinding.maskCount (scalarModes m).negative
          (DiskCovering.N16.Lower.Candidate.QuinticData.indexAt b) := by
    calc
      _ = DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding.maskCount (scalarModes m).negative
          (fun t => (row t).val) := by
            rw [matrix_maskCount_sum]
            apply Finset.sum_congr rfl
            intro t _
            simp [scalarSign_neg]
      _ = DiskCovering.N16.Lower.Candidate.QuinticScalarBinding.maskCount (scalarModes m).negative
          (fun t => (row t).val) := (scalarMaskCount_eq_matrix _ _).symm
      _ = DiskCovering.N16.Lower.Candidate.QuinticScalarBinding.maskCount (scalarModes m).negative
          (DiskCovering.N16.Lower.Candidate.QuinticData.indexAt b) := by
            rw [scalarMaskCount_eq_matrix, scalarMaskCount_eq_matrix]
            exact (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf_maskCount
              (scalarModes m).negative row).symm
  rw [hsum]

end
end DiskCovering.N16.Lower.Candidate.QuinticScalarPolar
