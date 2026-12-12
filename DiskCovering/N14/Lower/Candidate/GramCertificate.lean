module

public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.Energy.Analytic.AffineCosineEnvelope

@[expose] public section

/-! Three supplied Gram factors and ten fixed transports. We check the
transported factor identity directly against the actual mode sum. This
avoids a second abstract group-action or matrix-congruence development. -/
namespace DiskCovering.N14.Lower.Candidate.GramCertificate
open scoped BigOperators

abbrev Dimension := Fin 9
abbrev Vertex := Fin 10
abbrev Mode := Fin 1081

def metric (i j : Dimension) : ℚ := (if i=j then 1 else 0)-1/10
def gamma : ℚ := 3/1000

structure Certificate where
  frequency : Mode → Dimension → ℤ
  lower : Vertex → Mode → ℚ
  representative : Vertex → Fin 3
  factor : Fin 3 → Dimension → Dimension → ℚ
  pivot : Fin 3 → Dimension → ℚ
  transport : Vertex → Dimension → Dimension → ℚ

def lowerMatrix (c : Certificate) (v : Vertex) (i j : Dimension) : ℚ :=
  ∑ m, c.lower v m*(c.frequency m i : ℚ)*(c.frequency m j : ℚ)

/-- Factor indices are (original coordinate, factor column). -/
def transportedFactor (c : Certificate) (v : Vertex) (k i : Dimension) : ℚ :=
  ∑ a, c.transport v a i*c.factor (c.representative v) a k

def check (c : Certificate) : Bool := decide (
  (∀ r : Fin 3, ∀ k : Dimension, 0 ≤ c.pivot r k) ∧
  (∀ v : Vertex, ∀ i j : Dimension,
    lowerMatrix c v i j-gamma*metric i j =
      ∑ k, c.pivot (c.representative v) k *
        transportedFactor c v k i*transportedFactor c v k j))

theorem metric_quadratic (y : Dimension → ℝ) :
    Energy.Graph.GramDomination.quad (fun i j => (metric i j : ℝ)) y =
      (∑ i, (y i)^2) - (∑ i, y i)^2/10 := by
  simp only [Energy.Graph.GramDomination.quad,metric,Rat.cast_sub,Rat.cast_div,
    Rat.cast_one,Rat.cast_zero,Rat.cast_ofNat,apply_ite,sub_mul,Finset.sum_sub_distrib]
  have hdiag : (∑ i, ∑ j, ((if i=j then (1:ℝ) else 0)*y i*y j)) =
      ∑ i, (y i)^2 := by simp [ite_mul,pow_two]
  rw [hdiag]
  congr 1
  rw [pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem metric_lower (y : Dimension → ℝ) :
    (1/10:ℝ)*(∑ i, (y i)^2) ≤
      Energy.Graph.GramDomination.quad (fun i j => (metric i j : ℝ)) y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Dimension)
    (fun _ => (1:ℝ)) y
  norm_num at h
  rw [metric_quadratic]
  nlinarith only [h]

theorem sound (c : Certificate) (hc : check c=true) (v : Vertex) (y : Dimension → ℝ) :
    (3/10000:ℝ)*(∑ i, (y i)^2) ≤
      Energy.Graph.GramDomination.quad (fun i j => (lowerMatrix c v i j : ℝ)) y := by
  have h := of_decide_eq_true hc
  have hf (i j : Dimension) :
      (lowerMatrix c v i j : ℝ)-(gamma : ℝ)*(metric i j : ℝ) =
        ∑ k, (c.pivot (c.representative v) k : ℝ) *
          (transportedFactor c v k i : ℝ)*(transportedFactor c v k j : ℝ) := by
    exact_mod_cast h.2 v i j
  have hp (k : Dimension) : (0:ℝ) ≤ c.pivot (c.representative v) k := by
    exact_mod_cast h.1 (c.representative v) k
  have hgram := Energy.Graph.GramDomination.quad_lower_of_gram_difference
    (fun i j => (lowerMatrix c v i j : ℝ))
    (fun i j => (gamma : ℝ)*(metric i j : ℝ))
    (fun k i => (transportedFactor c v k i : ℝ))
    (fun k => (c.pivot (c.representative v) k : ℝ)) hf hp y
  have hscale : Energy.Graph.GramDomination.quad (fun i j => (gamma : ℝ)*(metric i j : ℝ)) y =
      (gamma : ℝ)*Energy.Graph.GramDomination.quad (fun i j => (metric i j : ℝ)) y := by
    simp only [Energy.Graph.GramDomination.quad,Finset.mul_sum,mul_assoc]
  rw [hscale] at hgram
  have hm := mul_le_mul_of_nonneg_left (metric_lower y)
    (by norm_num [gamma] : (0:ℝ) ≤ gamma)
  norm_num [gamma] at hgram hm
  linarith

theorem lowerMatrix_evaluate (c : Certificate) (v : Vertex) (y : Dimension → ℝ) :
    Energy.Graph.GramDomination.quad (fun i j => (lowerMatrix c v i j : ℝ)) y =
      ∑ m, (c.lower v m : ℝ)*(∑ i, (c.frequency m i : ℝ)*y i)^2 := by
  apply Energy.Graph.GramDomination.quad_gram_identity
    (fun i j => (lowerMatrix c v i j : ℝ))
    (fun m i => (c.frequency m i : ℝ)) (fun m => (c.lower v m : ℝ))
  intro i j
  simp only [lowerMatrix,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]

/-- This is a scalar second-derivative bound on an arbitrary complete
simplex. The mode envelopes are semantic inequalities on the same angles. -/
theorem curvature (c : Certificate) (hc : check c=true)
    (x : Vertex → ℝ) (hx : ∀ v, 0 ≤ x v) (hsum : ∑ v, x v=1)
    (coefficient : Mode → ℝ) (y : Dimension → ℝ)
    (henvelope : ∀ m, (∑ v, x v*(c.lower v m : ℝ)) ≤ coefficient m) :
    (3/10000:ℝ)*(∑ i, (y i)^2) ≤
      ∑ m, coefficient m*(∑ i, (c.frequency m i : ℝ)*y i)^2 := by
  have hl : (3/10000:ℝ)*(∑ i, (y i)^2) ≤
      ∑ v, x v*Energy.Graph.GramDomination.quad (fun i j => (lowerMatrix c v i j : ℝ)) y := by
    calc
      _ = ∑ v, x v*((3/10000:ℝ)*(∑ i, (y i)^2)) := by
        rw [← Finset.sum_mul,hsum,one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun v _ =>
        mul_le_mul_of_nonneg_left (sound c hc v y) (hx v))
  calc
    _ ≤ ∑ v, x v*Energy.Graph.GramDomination.quad (fun i j => (lowerMatrix c v i j : ℝ)) y := hl
    _ = ∑ m, (∑ v, x v*(c.lower v m : ℝ))*
        (∑ i, (c.frequency m i : ℝ)*y i)^2 := by
      simp_rw [lowerMatrix_evaluate,Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul,mul_assoc]
    _ ≤ _ := Finset.sum_le_sum (fun m _ =>
      mul_le_mul_of_nonneg_right (henvelope m) (sq_nonneg _))

end DiskCovering.N14.Lower.Candidate.GramCertificate
