module

public import DiskCovering.N16.Lower.Candidate.QuinticScalarFrequency
public import DiskCovering.N16.Lower.Candidate.QuinticSemantics
public import DiskCovering.Energy.Harmonic.HarmonicFourier

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticScalarFourierSemantics

open scoped BigOperators
open Energy.Harmonic.HarmonicFourier
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticScalarFrequency

abbrev AnchorIndex := Fin 12
abbrev ScalarIndex := Fin 67
abbrev PairIndex := DiskCovering.N16.Lower.Candidate.QuinticScalarFrequency.PairIndex
abbrev NonconstantScalarMode :=
  DiskCovering.N16.Lower.Candidate.QuinticScalarFrequency.NonconstantScalarMode

def scalarPhase (m : ScalarIndex) (θ : AnchorIndex → ℝ) : ℝ :=
  ∑ i : AnchorIndex, (scalarFrequency m i : ℝ) * θ i

noncomputable def proposalRodTerm (e : Fin 54) (m : ScalarIndex)
    (θ : AnchorIndex → ℝ) : ℝ :=
  (scalarModeCoefficient e (scalarPair m) : ℝ) *
    Real.cos (scalarPhase m θ)

theorem scalarFrequency_phase (i j : AnchorIndex) (θ : AnchorIndex → ℝ) :
    (∑ k : AnchorIndex, (pairFrequency i j k : ℝ) * θ k) = θ i - θ j := by
  simp_rw [pairFrequency, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
  calc
    (∑ k : AnchorIndex,
        ((if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0)) * θ k) =
      ∑ k : AnchorIndex,
        ((if k = i then (1 : ℝ) else 0) * θ k -
          (if k = j then 1 else 0) * θ k) := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
    _ = θ i - θ j := by rw [Finset.sum_sub_distrib]; simp

abbrev ReversePairIndex := {p : AnchorIndex × AnchorIndex // p.2.val < p.1.val}
abbrev PairPartition := Sum PairIndex (Sum AnchorIndex ReversePairIndex)

private def partitionPair : PairPartition → AnchorIndex × AnchorIndex
  | .inl p => p.1
  | .inr (.inl i) => (i, i)
  | .inr (.inr p) => p.1

private def pairPartitionEquiv : PairPartition ≃ AnchorIndex × AnchorIndex where
  toFun := partitionPair
  invFun := fun p =>
    if hlt : p.1.val < p.2.val then Sum.inl ⟨p, hlt⟩
    else if heq : p.1 = p.2 then Sum.inr (Sum.inl p.1)
    else Sum.inr (Sum.inr ⟨p, by
      have hne : p.1.val ≠ p.2.val := by
        intro h
        apply heq
        exact Fin.ext h
      omega⟩)
  left_inv := by
    intro p
    cases p with
    | inl p => simp [partitionPair, p.2]
    | inr p =>
      cases p with
      | inl i => simp [partitionPair]
      | inr p =>
        have hlt : ¬ p.1.1.val < p.1.2.val := by omega
        have heq : p.1.1 ≠ p.1.2 := by
          intro h
          have hv := congrArg Fin.val h
          omega
        simp [partitionPair, hlt, heq]
  right_inv := by
    intro p
    rcases p with ⟨i, j⟩
    by_cases hlt : i.val < j.val
    · simp [partitionPair, hlt]
    · by_cases heq : i = j
      · subst j
        simp [partitionPair]
      · simp [partitionPair, hlt, heq]

private def reversePairEquiv : PairIndex ≃ ReversePairIndex where
  toFun p := ⟨(p.1.2, p.1.1), by simpa using p.2⟩
  invFun p := ⟨(p.1.2, p.1.1), by simpa using p.2⟩
  left_inv := by intro p; apply Subtype.ext; rfl
  right_inv := by intro p; apply Subtype.ext; rfl

theorem quadratic_pair_expansion (D θ : AnchorIndex → ℝ) :
    Energy.Harmonic.HarmonicFourier.quadratic D θ =
      (∑ i : AnchorIndex, D i ^ 2) +
        2 * (∑ p : PairIndex,
          D p.1.1 * D p.1.2 * Real.cos (θ p.1.1 - θ p.1.2)) := by
  classical
  let f : AnchorIndex × AnchorIndex → ℝ := fun p =>
    D p.1 * D p.2 * Real.cos (θ p.1 - θ p.2)
  have hreverse :
      (∑ p : ReversePairIndex, f p.1) = ∑ p : PairIndex, f p.1 := by
    calc
      (∑ p : ReversePairIndex, f p.1) =
          ∑ p : PairIndex, f (reversePairEquiv p).1 :=
        (reversePairEquiv.sum_comp (fun p : ReversePairIndex => f p.1)).symm
      _ = ∑ p : PairIndex, f p.1 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [show (reversePairEquiv p).1 = (p.1.2, p.1.1) by rfl]
        simp only [f]
        rw [show θ p.1.2 - θ p.1.1 = -(θ p.1.1 - θ p.1.2) by ring,
          Real.cos_neg]
        ring
  have hsplit :
      (∑ p : AnchorIndex × AnchorIndex, f p) =
        (∑ p : PairIndex, f p.1) +
          ((∑ i : AnchorIndex, f (i, i)) +
            ∑ p : ReversePairIndex, f p.1) := by
    rw [← pairPartitionEquiv.sum_comp f]
    simp [pairPartitionEquiv, partitionPair, Fintype.sum_sum_type]
  have hquad : Energy.Harmonic.HarmonicFourier.quadratic D θ =
      ∑ p : AnchorIndex × AnchorIndex, f p := by
    simp [Energy.Harmonic.HarmonicFourier.quadratic, f, Fintype.sum_prod_type]
  rw [hquad, hsplit, hreverse]
  have hdiag : (∑ i : AnchorIndex, f (i, i)) = ∑ i : AnchorIndex, D i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [f, pow_two]
  rw [hdiag]
  simp only [f]
  ring

def scalar66Equiv : Fin 66 ≃ NonconstantScalarMode where
  toFun i := ⟨⟨i.val + 1, by omega⟩, by simp⟩
  invFun m := ⟨m.1.val - 1, by have hm := m.1.isLt; omega⟩
  left_inv := by intro i; apply Fin.ext; simp
  right_inv := by
    intro m
    apply Subtype.ext
    apply Fin.ext
    have hm : 0 < m.1.val := Nat.pos_of_ne_zero m.2
    change m.1.val - 1 + 1 = m.1.val
    omega

noncomputable def scalar66PairEquiv : Fin 66 ≃ PairIndex :=
  scalar66Equiv.trans scalarModePairEquiv

private theorem scalarFrequency_zero (i : AnchorIndex) :
    scalarFrequency (0 : ScalarIndex) i = 0 := by
  have h := scalar_pair_shape (0 : ScalarIndex)
  simpa [scalarPairShape] using h i

theorem proposal_rod_quadratic_fourier (e : Fin 54) (θ : AnchorIndex → ℝ) :
    Energy.Harmonic.HarmonicFourier.quadratic
        (fun i : AnchorIndex => (proposalDifference e i : ℝ)) θ =
      ∑ m : ScalarIndex, proposalRodTerm e m θ := by
  classical
  let D : AnchorIndex → ℝ := fun i => (proposalDifference e i : ℝ)
  let f : ScalarIndex → ℝ := fun m => proposalRodTerm e m θ
  have hzero : f 0 = ∑ i : AnchorIndex, D i ^ 2 := by
    simp [f, proposalRodTerm, scalarPair, scalarModeCoefficient, scalarPhase,
      scalarFrequency_zero, D]
  have hnonzero :
      (∑ i : Fin 66, f ⟨i.val + 1, by omega⟩) =
        ∑ p : PairIndex,
          2 * D p.1.1 * D p.1.2 * Real.cos (θ p.1.1 - θ p.1.2) := by
    let g : PairIndex → ℝ := fun p =>
      2 * D p.1.1 * D p.1.2 * Real.cos (θ p.1.1 - θ p.1.2)
    have hterm (i : Fin 66) : f ⟨i.val + 1, by omega⟩ = g (scalar66PairEquiv i) := by
      let m : NonconstantScalarMode := scalar66Equiv i
      let p : PairIndex := scalarModePair m
      have hp : scalar66PairEquiv i = p := rfl
      have hpair : scalarPair m.1 = some p.1 := scalarPair_eq_modePair m
      have hfreq : ∀ k : AnchorIndex,
          scalarFrequency m.1 k = pairFrequency p.1.1 p.1.2 k :=
        scalarModePair_frequency m
      have hphase : scalarPhase m.1 θ = θ p.1.1 - θ p.1.2 := by
        unfold scalarPhase
        rw [show scalarFrequency m.1 = pairFrequency p.1.1 p.1.2 from funext hfreq]
        exact scalarFrequency_phase p.1.1 p.1.2 θ
      change (scalarModeCoefficient e (scalarPair m.1) : ℝ) *
          Real.cos (scalarPhase m.1 θ) = g (scalar66PairEquiv i)
      rw [hpair, hphase, hp]
      simp [g, scalarModeCoefficient, D]
    calc
      _ = ∑ i : Fin 66, g (scalar66PairEquiv i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hterm i
      _ = ∑ p : PairIndex, g p := scalar66PairEquiv.sum_comp g
  have hsum :
      (∑ m : ScalarIndex, f m) = f 0 + ∑ i : Fin 66, f ⟨i.val + 1, by omega⟩ := by
    simpa [Fin.succ] using (Fin.sum_univ_succ f)
  calc
    Energy.Harmonic.HarmonicFourier.quadratic D θ =
        (∑ i : AnchorIndex, D i ^ 2) +
          2 * (∑ p : PairIndex,
            D p.1.1 * D p.1.2 * Real.cos (θ p.1.1 - θ p.1.2)) :=
      quadratic_pair_expansion D θ
    _ = (∑ i : AnchorIndex, D i ^ 2) +
          ∑ p : PairIndex,
            2 * D p.1.1 * D p.1.2 * Real.cos (θ p.1.1 - θ p.1.2) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ = f 0 + ∑ i : Fin 66, f ⟨i.val + 1, by omega⟩ := by
      rw [hzero, hnonzero]
    _ = ∑ m : ScalarIndex, f m := hsum.symm

end DiskCovering.N16.Lower.Candidate.QuinticScalarFourierSemantics
