module

public import DiskCovering.N16.Lower.Candidate.Certificate
public import DiskCovering.N16.Lower.Candidate.IntegerCertificate
public import DiskCovering.N16.Lower.Candidate.IntegerBinding
public import DiskCovering.N16.Lower.Candidate.IntegerTopologyBinding
public import DiskCovering.N16.Lower.Candidate.IntegerResidualBinding

@[expose] public section

namespace DiskCovering.N16.Lower.Candidate


namespace IntegerBridge

open DiskCovering.N16.Lower.Candidate.Certificate
open DiskCovering.N16.Lower.Candidate.IntegerCertificate
open DiskCovering.N16.Lower.Candidate.IntegerBinding

def toRational (cert : ScaledCertificate) : Certificate where
  bits := 120
  order := cert.order
  faces := cert.faces
  edges := cert.edges
  weights := fun e =>
    (cert.weights e : ℚ) / (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)
  target :=
    (cert.target : ℚ) / (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)
  inverse := fun i j =>
    (cert.inverse i j : ℚ) / (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)
  response := fun i j =>
    (cert.response i j : ℚ) / (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)

theorem certificate_ext {a b : Certificate}
    (hbits : a.bits = b.bits)
    (horder : a.order = b.order)
    (hfaces : a.faces = b.faces)
    (hedges : a.edges = b.edges)
    (hweights : a.weights = b.weights)
    (htarget : a.target = b.target)
    (hinverse : a.inverse = b.inverse)
    (hresponse : a.response = b.response) :
    a = b := by
  cases a
  cases b
  simp_all

set_option maxHeartbeats 0 in
theorem toRational_actual :
    toRational DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual =
      DiskCovering.N16.Lower.Candidate.Certificate.actual := by
  apply certificate_ext
  · rfl
  · exact funext (fun i =>
      (DiskCovering.N16.Lower.Candidate.IntegerTopologyBinding.topology_binding.1 i).symm)
  · exact funext (fun i =>
      (DiskCovering.N16.Lower.Candidate.IntegerTopologyBinding.topology_binding.2.1 i).symm)
  · exact funext (fun e =>
      (DiskCovering.N16.Lower.Candidate.IntegerTopologyBinding.topology_binding.2.2.1 e).symm)
  · exact funext (fun e => by
      simpa [toRational, DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual,
        DiskCovering.N16.Lower.Candidate.Certificate.actual,
        DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat,
        DiskCovering.N16.Lower.Candidate.IntegerBinding.scaleNat] using
        (DiskCovering.N16.Lower.Candidate.IntegerBinding.weights_value_binding e))
  · simpa [toRational, DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual,
      DiskCovering.N16.Lower.Candidate.Certificate.actual, DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat,
      DiskCovering.N16.Lower.Candidate.IntegerBinding.scaleNat] using
      DiskCovering.N16.Lower.Candidate.IntegerBinding.target_value_binding
  · exact funext (fun i => funext (fun j => by
      simpa [toRational, DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual,
        DiskCovering.N16.Lower.Candidate.Certificate.actual,
        DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat,
        DiskCovering.N16.Lower.Candidate.IntegerBinding.scaleNat] using
        (DiskCovering.N16.Lower.Candidate.IntegerBinding.inverse_value_binding i j)))
  · exact funext (fun i => funext (fun j => by
      simpa [toRational, DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual,
        DiskCovering.N16.Lower.Candidate.Certificate.actual,
        DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat,
        DiskCovering.N16.Lower.Candidate.IntegerBinding.scaleNat] using
        (DiskCovering.N16.Lower.Candidate.IntegerBinding.response_value_binding i j)))

lemma abs_scaled_bound {n : Int}
    (h : n.natAbs * 10^20 ≤ DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat) :
    |(n : ℚ) / (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)| ≤
      (1 / 10^20 : ℚ) := by
  have hq : (0 : ℚ) < (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
    norm_num [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat]
  have hq10 : (0 : ℚ) < (10^20 : ℚ) := by norm_num
  have h' : (n.natAbs : ℚ) * (10^20 : ℚ) ≤
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
    exact_mod_cast h
  rw [abs_div, abs_of_pos hq]
  rw [← Int.cast_abs]
  rw [← Nat.cast_natAbs]
  apply (div_le_iff₀ hq).2
  calc
    (n.natAbs : ℚ) ≤
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) / (10^20 : ℚ) :=
      (le_div_iff₀ hq10).2 h'
    _ = (1 / 10^20 : ℚ) *
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by ring

lemma target_of_scaled
    {t : Int}
    (hlo : 9 * DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat < 100 * t)
    (hhi : 10 * t < DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat) :
    (9 / 100 : ℚ) <
        (t : ℚ) / (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) ∧
      (t : ℚ) / (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) <
        (1 / 10 : ℚ) := by
  have hq : (0 : ℚ) < (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
    norm_num [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat]
  have hlo' : (9 : ℚ) * DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat <
      100 * (t : ℚ) := by
    exact_mod_cast hlo
  have hhi' : (10 : ℚ) * (t : ℚ) <
      DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat := by
    exact_mod_cast hhi
  constructor
  · apply (lt_div_iff₀ hq).2
    nlinarith [hlo']
  · apply (div_lt_iff₀ hq).2
    nlinarith [hhi']

set_option maxHeartbeats 0 in
theorem targetFacts_of_scaled {cert : ScaledCertificate}
    (h : DiskCovering.N16.Lower.Candidate.IntegerCertificate.targetFacts cert) :
    DiskCovering.N16.Lower.Candidate.Certificate.targetFacts (toRational cert) := by
  change (9 / 100 : ℚ) <
      (cert.target : ℚ) /
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) ∧
    (cert.target : ℚ) /
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) < (1 / 10 : ℚ)
  exact target_of_scaled h.1 h.2

set_option maxHeartbeats 0 in
theorem weightFacts_of_scaled {cert : ScaledCertificate}
    (h : DiskCovering.N16.Lower.Candidate.IntegerCertificate.weightFacts cert) :
    DiskCovering.N16.Lower.Candidate.Certificate.weightFacts (toRational cert) := by
  rcases h with ⟨hpos, hsum⟩
  constructor
  · intro e
    have hn : (0 : ℚ) < (cert.weights e : ℚ) := by
      exact_mod_cast hpos e
    have hq : (0 : ℚ) <
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
      norm_num [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat]
    exact div_pos hn hq
  · have habs := abs_scaled_bound hsum
    calc
      |(∑ e, ((cert.weights e : ℚ) /
          (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ))) - 1| =
          |((∑ e, cert.weights e : Int) : ℚ) /
            (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) - 1| := by
        congr 1
        rw [← Finset.sum_div]
        simp
      _ = |(((∑ e, cert.weights e -
          DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleInt : Int) : ℚ) /
            (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ))| := by
        congr 1
        push_cast
        field_simp [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat,
          DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleInt]
        norm_num [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat,
          DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleInt]
      _ ≤ (1 / 10^20 : ℚ) := habs
      _ = DiskCovering.N16.Lower.Candidate.Input.epsilon := by
        norm_num [DiskCovering.N16.Lower.Candidate.Input.epsilon]

set_option maxHeartbeats 0 in
theorem responseFacts_of_scaled {cert : ScaledCertificate}
    (h : DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseFacts cert) :
    DiskCovering.N16.Lower.Candidate.Certificate.responseFacts (toRational cert) := by
  have hq : (0 : ℚ) <
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
    norm_num [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat]
  intro i
  rcases h i with ⟨hrow, hbounds⟩
  constructor
  · change (∑ j, (cert.response i j : ℚ) /
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)) = 1
    rw [← Finset.sum_div]
    have hrow' : (∑ j, cert.response i j : Int) =
        DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleInt := by
      simpa [DiskCovering.N16.Lower.Candidate.IntegerCertificate.rowSum] using hrow
    have hrow_rat : (∑ j, (cert.response i j : ℚ)) =
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleInt : ℚ) := by
      exact_mod_cast hrow'
    rw [hrow_rat]
    norm_num [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleInt,
      DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat]
  · intro j
    rcases hbounds j with ⟨hlower, hupper⟩
    constructor
    · apply (lt_div_iff₀ hq).2
      rw [show DiskCovering.N16.Lower.Candidate.Input.epsilon = (1 / 10^20 : ℚ) by
        norm_num [DiskCovering.N16.Lower.Candidate.Input.epsilon]]
      have hlower' : (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) <
          (cert.response i j : ℚ) * (10^20 : ℚ) := by
        exact_mod_cast hlower
      nlinarith [hlower']
    · apply (div_lt_iff₀ hq).2
      rw [show DiskCovering.N16.Lower.Candidate.Input.epsilon = (1 / 10^20 : ℚ) by
        norm_num [DiskCovering.N16.Lower.Candidate.Input.epsilon]]
      have hupper' : (cert.response i j : ℚ) * (10^20 : ℚ) <
          (10^20 - 1 : ℚ) *
            (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
        exact_mod_cast hupper
      nlinarith [hupper']

set_option maxHeartbeats 0 in
lemma laplacianEntry_scale
    (es : Fin 54 → Fin 38 × Fin 38) (w : Fin 54 → Int)
    (u v : Fin 38) :
    DiskCovering.N16.Lower.Candidate.Certificate.laplacianEntry es
        (fun e => (w e : ℚ) /
          (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)) u v =
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.laplacianEntry es w u v : ℚ) /
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
  by_cases huv : u = v
  · simp [DiskCovering.N16.Lower.Candidate.Certificate.laplacianEntry,
      DiskCovering.N16.Lower.Candidate.IntegerCertificate.laplacianEntry,
      DiskCovering.N16.Lower.Candidate.Certificate.incident,
      DiskCovering.N16.Lower.Candidate.IntegerCertificate.incident, huv]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : (es x).1 = v ∨ (es x).2 = v <;> simp [h]
  · simp [DiskCovering.N16.Lower.Candidate.Certificate.laplacianEntry,
      DiskCovering.N16.Lower.Candidate.IntegerCertificate.laplacianEntry,
      DiskCovering.N16.Lower.Candidate.Certificate.joins,
      DiskCovering.N16.Lower.Candidate.IntegerCertificate.joins, huv]
    rw [neg_div]
    rw [Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : (es x).1 = u ∧ (es x).2 = v ∨
        (es x).1 = v ∧ (es x).2 = u <;> simp [h]

lemma dot_scale
    (a b : Fin 26 → Int) :
    (∑ k, (a k : ℚ) /
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) *
      ((b k : ℚ) /
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ))) =
      ((∑ k, a k * b k : Int) : ℚ) /
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by
  have hq : (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) ≠ 0 := by
    norm_num [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat]
  calc
    (∑ k, (a k : ℚ) /
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) *
      ((b k : ℚ) /
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ))) =
        ∑ k, ((a k : ℚ) * (b k : ℚ)) /
          (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by
      apply Finset.sum_congr rfl
      intro k hk
      field_simp [hq]
    _ = ((∑ k, a k * b k : Int) : ℚ) /
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by
      rw [← Finset.sum_div]
      simp

lemma freeLaplacian_scale_actual (i j : Fin 26) :
    DiskCovering.N16.Lower.Candidate.Certificate.freeLaplacian
        (toRational DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual) i j =
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.freeLaplacian
        DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual i j : ℚ) /
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
  simpa [toRational, DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual,
    DiskCovering.N16.Lower.Candidate.Certificate.freeLaplacian,
    DiskCovering.N16.Lower.Candidate.IntegerCertificate.freeLaplacian,
    DiskCovering.N16.Lower.Candidate.freeNode, DiskCovering.N16.Lower.Candidate.IntegerCertificate.freeNode] using
    (laplacianEntry_scale DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.edges
      DiskCovering.N16.Lower.Candidate.IntegerInput.weights
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.freeNode i)
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.freeNode j))

set_option maxHeartbeats 0 in
lemma inverseResidual_scale_actual (i j : Fin 26) :
    DiskCovering.N16.Lower.Candidate.Certificate.inverseResidual
        (toRational DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual) i j =
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.inverseResidual i j : ℚ) /
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by
  have hq : (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) ≠ 0 := by
    norm_num [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat]
  have hdot := dot_scale
    (fun k => DiskCovering.N16.Lower.Candidate.IntegerInput.inverse i k)
    (fun k => DiskCovering.N16.Lower.Candidate.IntegerCertificate.freeLaplacian
      DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual k j)
  rw [DiskCovering.N16.Lower.Candidate.Certificate.inverseResidual]
  change (∑ k, (DiskCovering.N16.Lower.Candidate.IntegerInput.inverse i k : ℚ) /
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) *
        DiskCovering.N16.Lower.Candidate.Certificate.freeLaplacian
          (toRational DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual) k j) -
      (if i == j then 1 else 0) = _
  simp_rw [freeLaplacian_scale_actual]
  rw [hdot]
  rw [DiskCovering.N16.Lower.Candidate.IntegerResidualBinding.residual_binding i j]
  by_cases hij : i = j
  · simp [DiskCovering.N16.Lower.Candidate.IntegerCertificate.inverseResidualComputed,
      DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual,
      DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleInt,
      DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat, hij]
    field_simp [hq];
      norm_num [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat]
  · simp [DiskCovering.N16.Lower.Candidate.IntegerCertificate.inverseResidualComputed,
      DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual,
      DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat, hij]

lemma responseDifference_scale_actual (e : Fin 54) (j : Fin 12) :
    DiskCovering.N16.Lower.Candidate.Certificate.responseDifference
        (toRational DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual) e j =
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseDifference
        DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual e j : ℚ) /
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
  have hq : (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) ≠ 0 := by
    norm_num [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat]
  by_cases h1 : (DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.edges e).1.val < 12 <;>
    by_cases h1j : (DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.edges e).1.val = j.val <;>
    by_cases h2 : (DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.edges e).2.val < 12 <;>
    by_cases h2j : (DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.edges e).2.val = j.val <;>
      simp [toRational, DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual,
        DiskCovering.N16.Lower.Candidate.Certificate.responseDifference,
        DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseDifference,
        DiskCovering.N16.Lower.Candidate.Certificate.responseAt,
        DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseAt,
        DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleInt,
        DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat, h1, h1j, h2, h2j] <;>
      field_simp [hq]

set_option maxHeartbeats 0 in
theorem rodFacts_of_scaled_actual
    (h : DiskCovering.N16.Lower.Candidate.IntegerCertificate.rodFacts
      DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual) :
    DiskCovering.N16.Lower.Candidate.Certificate.rodFacts
      (toRational DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual) := by
  have hq : (0 : ℚ) <
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
    norm_num [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat]
  intro e
  rcases h e with ⟨hsum, hbound⟩
  constructor
  · calc
      ∑ j, DiskCovering.N16.Lower.Candidate.Certificate.responseDifference
          (toRational DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual) e j =
          ∑ j, (DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseDifference
            DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual e j : ℚ) /
              (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
            simp_rw [responseDifference_scale_actual]
      _ = ((∑ j, DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseDifference
          DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual e j : Int) : ℚ) /
            (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
            rw [← Finset.sum_div]
            simp
      _ = 0 := by
        rw [hsum]
        norm_num
  · calc
      ∑ j, |DiskCovering.N16.Lower.Candidate.Certificate.responseDifference
          (toRational DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual) e j| =
          ∑ j, (Int.natAbs
            (DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseDifference
              DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual e j) : ℚ) /
            (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [responseDifference_scale_actual]
            rw [abs_div, abs_of_pos hq]
            rw [← Int.cast_abs]
            rw [← Nat.cast_natAbs]
      _ = ((∑ j, Int.natAbs
          (DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseDifference
            DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual e j) : Nat) : ℚ) /
            (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
            rw [← Finset.sum_div]
            simp
      _ ≤ 2 := by
        apply (div_le_iff₀ hq).2
        have hbound' :
            ((∑ j, Int.natAbs
              (DiskCovering.N16.Lower.Candidate.IntegerCertificate.responseDifference
                DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual e j) : Nat) : ℚ) ≤
              (2 : ℚ) * (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
          exact_mod_cast hbound
        exact hbound'

end IntegerBridge
end DiskCovering.N16.Lower.Candidate
