module

public import DiskCovering.Energy.Simplex.QuinticSimplex
public import DiskCovering.N16.Lower.Candidate.QuinticCoefficientBinding
public import DiskCovering.N16.Lower.Candidate.QuinticScalarCoefficientBinding

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticSemantics

open scoped BigOperators Matrix
open Exact.Matrix.FiniteMatrixCertificate
open Energy.Simplex.QuinticSimplex
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding
open DiskCovering.N16.Lower.Candidate.QuinticCoefficientBinding
open DiskCovering.N16.Lower.Candidate.QuinticScalarBinding
open DiskCovering.N16.Lower.Candidate.QuinticScalarCoefficientBinding

abbrev BIndex := Fin 5
abbrev ModeIndex := Fin 2278
abbrev ScalarIndex := Fin 67
abbrev FreeIndex := Fin 11

def coefficientScale : ℚ := 1000000000000000000
def safetyR : ℚ := (10000000000000 : ℚ) / coefficientScale

def modeFrequency (m : ModeIndex) (d : FreeIndex) : ℚ :=
  ((modes m).frequency ⟨d.val+1, by omega⟩ : ℚ)

def tableP (b : Fin 4368) (m : Mode) : Fin 6 :=
  Fin.ofNat 6
    (DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding.maskCount
      m.positive (indexAt b))

def tableQ (b : Fin 4368) (m : Mode) : Fin 6 :=
  Fin.ofNat 6
    (DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding.maskCount
      m.negative (indexAt b))

def modeRounded (b : Fin 4368) (m : ModeIndex)
    (_i _j _k _l _q : BIndex) : ℚ :=
  ((modes m).u * cosTable (modes m).radius (tableP b (modes m))
      (tableQ b (modes m)) +
    (modes m).v * sinTable (modes m).radius (tableP b (modes m))
      (tableQ b (modes m)) : ℚ) / coefficientScale

def modeRemainder (m : ModeIndex) : ℚ :=
  ((modes m).remainder * tableScale : ℚ) / coefficientScale

def coefficientMatrixAt (b : Fin 4368)
    (i j k l q : BIndex) : Matrix FreeIndex FreeIndex ℚ :=
  quinticCoefficientMatrix modeFrequency
    (modeRounded b) modeRemainder i j k l q -
      safetyR • (1 : Matrix FreeIndex FreeIndex ℚ)

theorem coefficientMatrixAt_entry (b : Fin 4368)
    (i j k l q : BIndex) (p r : FreeIndex) :
    coefficientMatrixAt b i j k l q p r =
      ((∑ m : ModeIndex,
        tableCoefficientAt (indexAt b) (modes m) *
          (modes m).frequency ⟨p.val+1, by omega⟩ *
          (modes m).frequency ⟨r.val+1, by omega⟩) -
        if p = r then 10000000000000 else 0 : ℚ) / coefficientScale := by
  have hterm (m : ModeIndex) :
      (modeRounded b m i j k l q - modeRemainder m) *
          modeFrequency m p * modeFrequency m r =
        (tableCoefficientAt (indexAt b) (modes m) *
          (modes m).frequency ⟨p.val+1, by omega⟩ *
          (modes m).frequency ⟨r.val+1, by omega⟩ : ℚ) /
          coefficientScale := by
    simp [modeRounded, modeRemainder, modeFrequency, tableP, tableQ,
      tableCoefficientAt, coefficientScale]
    ring
  by_cases hpr : p = r
  · subst r
    have hmat : coefficientMatrixAt b i j k l q p p =
        (∑ m : ModeIndex,
          (tableCoefficientAt (indexAt b) (modes m) *
            (modes m).frequency ⟨p.val+1, by omega⟩ *
            (modes m).frequency ⟨p.val+1, by omega⟩ : ℚ) /
            coefficientScale) -
          (10000000000000 : ℚ) / coefficientScale := by
      simp only [coefficientMatrixAt, quinticCoefficientMatrix,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
      simp_rw [hterm]
      simp [safetyR, coefficientScale]
    rw [hmat]
    have hsum := Finset.sum_div (Finset.univ : Finset ModeIndex)
      (fun m => (tableCoefficientAt (indexAt b) (modes m) *
        (modes m).frequency ⟨p.val+1, by omega⟩ *
        (modes m).frequency ⟨p.val+1, by omega⟩ : ℚ)) coefficientScale
    rw [← hsum]
    push_cast
    simp only [ite_true]
    ring
  · have hmat : coefficientMatrixAt b i j k l q p r =
        ∑ m : ModeIndex,
          (tableCoefficientAt (indexAt b) (modes m) *
            (modes m).frequency ⟨p.val+1, by omega⟩ *
            (modes m).frequency ⟨r.val+1, by omega⟩ : ℚ) /
            coefficientScale := by
      simp only [coefficientMatrixAt, quinticCoefficientMatrix,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hpr]
      simp_rw [hterm]
      simp [safetyR, coefficientScale]
    rw [hmat]
    have hsum := Finset.sum_div (Finset.univ : Finset ModeIndex)
      (fun m => (tableCoefficientAt (indexAt b) (modes m) *
        (modes m).frequency ⟨p.val+1, by omega⟩ *
        (modes m).frequency ⟨r.val+1, by omega⟩ : ℚ)) coefficientScale
    rw [← hsum]
    push_cast
    simp [hpr]

def scalarP (b : Fin 4368) (m : ScalarMode) : Fin 6 :=
  Fin.ofNat 6
    (DiskCovering.N16.Lower.Candidate.QuinticScalarBinding.maskCount
      m.positive (indexAt b))

def scalarQ (b : Fin 4368) (m : ScalarMode) : Fin 6 :=
  Fin.ofNat 6
    (DiskCovering.N16.Lower.Candidate.QuinticScalarBinding.maskCount
      m.negative (indexAt b))

def scalarRounded (b : Fin 4368) (m : ScalarIndex)
    (_i _j _k _l _q : BIndex) (e : Fin 54) : ℚ :=
  ((scalarModes m).u e * cosTable (scalarModes m).radius
      (scalarP b (scalarModes m)) (scalarQ b (scalarModes m)) +
    (scalarModes m).v e * sinTable (scalarModes m).radius
      (scalarP b (scalarModes m)) (scalarQ b (scalarModes m)) : ℚ)
      / coefficientScale

def scalarRemainder (m : ScalarIndex) (e : Fin 54) : ℚ :=
  ((scalarModes m).remainder e * tableScale : ℚ) / coefficientScale

theorem scalar_average_entry (b : Fin 4368) (i j k l q : BIndex)
    (e : Fin 54) :
    (∑ m : ScalarIndex,
      (scalarRounded b m i j k l q e + scalarRemainder m e)) =
      (scalarUpperAt b e : ℚ) / coefficientScale := by
  have hterm (m : ScalarIndex) :
      scalarRounded b m i j k l q e + scalarRemainder m e =
        (scalarCoefficientAt (indexAt b) (scalarModes m) e : ℚ) /
          coefficientScale := by
    simp [scalarRounded, scalarRemainder, scalarP, scalarQ,
      scalarCoefficientAt, coefficientScale]
    ring
  calc
    _ = ∑ m : ScalarIndex,
        (scalarCoefficientAt (indexAt b) (scalarModes m) e : ℚ) /
          coefficientScale := by
      apply Finset.sum_congr rfl
      intro m hm
      exact hterm m
    _ = (scalarUpperAt b e : ℚ) / coefficientScale := by
      have hsum := Finset.sum_div (Finset.univ : Finset ScalarIndex)
        (fun m => (scalarCoefficientAt (indexAt b) (scalarModes m) e : ℚ))
        coefficientScale
      rw [← hsum]
      simp [scalarUpperAt]

end DiskCovering.N16.Lower.Candidate.QuinticSemantics
