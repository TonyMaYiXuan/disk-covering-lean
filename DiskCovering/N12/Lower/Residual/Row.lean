module

public import DiskCovering.N12.Lower.Residual.MatrixReplay
public import DiskCovering.N12.Lower.Residual.Forest

@[expose] public section

namespace DiskCovering.N12.Lower.Residual
open Energy.Graph (weightedEnergy)
open scoped BigOperators
open Exact.Interval.GapAngleBox

structure Row (n e m : ℕ) where
  weightInput : VectorInput e
  coefficientInput : VectorInput m
  pivots : List (Fin n)

def Row.weight {n e m : ℕ} (row : Row n e m) : Fin e → ℚ :=
  row.weightInput.values

def Row.coefficient {n e m : ℕ} (row : Row n e m) : Fin m → ℚ :=
  row.coefficientInput.values

def Row.directCheckDecoded {n e m : ℕ} (edges : Fin e → Fin n × Fin n)
    (anchorPairs : Fin m → Fin n × Fin n) (pivots : List (Fin n))
    (weight : Fin e → ℚ) (coefficient : Fin m → ℚ) : Bool :=
  let initial := freeze (edgeNetworkQ edges weight)
  let final := replay initial pivots
  let lower := freeze (edgeNetworkQ anchorPairs (fun k => coefficient k/2))
  haveI : DecidablePred (fun i : Fin n => ∀ j : Fin n, lower i j ≤ final i j) :=
    fun _ => Fintype.decidableForallFintype
  decide ((∀ k, 0 ≤ weight k) ∧ (∑ k, weight k) = 1 ∧
      (∀ k, 0 ≤ coefficient k)) &&
  replayCheck initial pivots &&
  decide (∀ i j, lower i j ≤ final i j)

def Row.checkDecoded {n e m : ℕ} (edges : Fin e → Fin n × Fin n)
    (anchorPairs : Fin m → Fin n × Fin n) (pivots : List (Fin n))
    (weight : Fin e → ℚ) (coefficient : Fin m → ℚ) : Bool :=
  let initial := MatrixReplay.materialize (edgeNetworkQ edges weight)
  let result := MatrixReplay.checked initial pivots
  let lower := MatrixReplay.materialize
    (edgeNetworkQ anchorPairs (fun k => coefficient k/2))
  haveI : DecidablePred (fun i : Fin n => ∀ j : Fin n,
      MatrixReplay.read lower i j ≤ MatrixReplay.read result.2 i j) :=
    fun _ => Fintype.decidableForallFintype
  decide ((∀ k, 0 ≤ weight k) ∧ (∑ k, weight k) = 1 ∧
      (∀ k, 0 ≤ coefficient k)) &&
  result.1 && decide (∀ i j : Fin n,
    MatrixReplay.read lower i j ≤ MatrixReplay.read result.2 i j)

theorem Row.checkDecoded_eq {n e m : ℕ} (edges : Fin e → Fin n × Fin n)
    (anchorPairs : Fin m → Fin n × Fin n) (pivots : List (Fin n))
    (weight : Fin e → ℚ) (coefficient : Fin m → ℚ) :
    Row.checkDecoded edges anchorPairs pivots weight coefficient =
      Row.directCheckDecoded edges anchorPairs pivots weight coefficient := by
  apply Bool.eq_iff_iff.mpr
  simp only [Row.checkDecoded, Row.directCheckDecoded, Bool.and_eq_true,
    decide_eq_true_eq]
  rw [(MatrixReplay.checked_eq _ _).2,
    (MatrixReplay.checked_eq _ _).1, MatrixReplay.read_materialize,
    MatrixReplay.read_materialize, freeze_eq, freeze_eq]

def Row.mathematicalCheck {n e m : ℕ} (edges : Fin e → Fin n × Fin n)
    (anchorPairs : Fin m → Fin n × Fin n) (row : Row n e m) : Bool :=
  Row.directCheckDecoded edges anchorPairs row.pivots row.weight row.coefficient

/-- Decode each original vector once before entering the network loops. -/
def Row.check {n e m : ℕ} (edges : Fin e → Fin n × Fin n)
    (anchorPairs : Fin m → Fin n × Fin n) (row : Row n e m) : Bool :=
  match row.weightInput.decode, row.coefficientInput.decode with
  | some weight, some coefficient =>
      Row.checkDecoded edges anchorPairs row.pivots weight coefficient
  | _, _ => false

/-- No default decoded vector is accepted as an original stress row. -/
theorem Row.inputs_decoded {n e m : ℕ} (edges : Fin e → Fin n × Fin n)
    (anchorPairs : Fin m → Fin n × Fin n) (row : Row n e m)
    (hcheck : row.check edges anchorPairs = true) :
    (∃ w, row.weightInput.decode = some w ∧ row.weight = w) ∧
    (∃ c, row.coefficientInput.decode = some c ∧ row.coefficient = c) := by
  cases hw : row.weightInput.decode with
  | none => simp only [Row.check, hw, Bool.false_eq_true] at hcheck
  | some weight =>
      cases hc : row.coefficientInput.decode with
      | none => simp only [Row.check, hw, hc, Bool.false_eq_true] at hcheck
      | some coefficient =>
          exact ⟨⟨weight, rfl, row.weightInput.values_of_decode weight hw⟩,
            ⟨coefficient, rfl, row.coefficientInput.values_of_decode coefficient hc⟩⟩

theorem Row.mathematicalCheck_of_check {n e m : ℕ}
    (edges : Fin e → Fin n × Fin n) (anchorPairs : Fin m → Fin n × Fin n)
    (row : Row n e m) (hcheck : row.check edges anchorPairs = true) :
    row.mathematicalCheck edges anchorPairs = true := by
  obtain ⟨⟨weight, hw, hweight⟩, ⟨coefficient, hc, hcoefficient⟩⟩ :=
    row.inputs_decoded edges anchorPairs hcheck
  simpa only [Row.check, hw, hc, Row.checkDecoded_eq, Row.mathematicalCheck,
    hweight, hcoefficient] using hcheck

theorem networkEnergy_mono {n : ℕ} (A B : Fin n → Fin n → ℝ)
    (h : ∀ i j, A i j ≤ B i j) (z : Fin n → Point) :
    Energy.Graph.networkEnergy A z ≤ Energy.Graph.networkEnergy B z := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1/2)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right (h i j)
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- No support assumption about the output matrix is necessary. The
checked pair network is pointwise below the complete Schur output, so
uneliminated free components can only add nonnegative geometric energy. -/
theorem Row.sound {n e b m : ℕ} (edges : Fin e → Fin n × Fin n)
    (anchorPairs : Fin m → Fin n × Fin n) (pairs : Fin m → ℕ × ℕ)
    (row : Row n e m) (hcheck : row.check edges anchorPairs = true)
    (z : Fin n → Point) (g : Fin b → ℝ) (s : ℝ)
    (hrods : ∀ k, sqDist (z (edges k).1) (z (edges k).2) ≤ s^2)
    (harcs : ∀ k, sqDist (z (anchorPairs k).1) (z (anchorPairs k).2) =
      2*(1-Real.cos (segmentSumR g (pairs k).1 (pairs k).2))) :
    rowEnergy pairs row.coefficient g ≤ s^2 := by
  have hmath : row.mathematicalCheck edges anchorPairs = true :=
    row.mathematicalCheck_of_check edges anchorPairs hcheck
  have hc : ((∀ k, 0 ≤ row.weight k) ∧ (∑ k, row.weight k) = 1 ∧
        (∀ k, 0 ≤ row.coefficient k)) ∧
      replayCheck (edgeNetworkQ edges row.weight) row.pivots = true ∧
      (∀ i j, edgeNetworkQ anchorPairs (fun k => row.coefficient k/2) i j ≤
        replay (edgeNetworkQ edges row.weight) row.pivots i j) := by
    simpa only [Row.mathematicalCheck, Row.directCheckDecoded, freeze_eq, Bool.and_eq_true,
      decide_eq_true_eq, and_assoc] using hmath
  have hlower := networkEnergy_mono
    (realNetwork (edgeNetworkQ anchorPairs (fun k => row.coefficient k/2)))
    (realNetwork (replay (edgeNetworkQ edges row.weight) row.pivots))
    (by intro i j; dsimp only [realNetwork]; exact_mod_cast hc.2.2 i j) z
  have hupper := replay_energy_le_rod_bound edges row.weight row.pivots z s
    hc.2.1 ⟨hc.1.1,hc.1.2.1⟩ hrods
  have hid : Energy.Graph.networkEnergy
      (realNetwork (edgeNetworkQ anchorPairs (fun k => row.coefficient k/2))) z =
      rowEnergy pairs row.coefficient g := by
    rw [realNetwork_edgeNetworkQ, Energy.Graph.networkEnergy_edgeNetwork]
    unfold Energy.Graph.weightedEnergy rowEnergy
    apply Finset.sum_congr rfl
    intro k _
    rw [harcs k]
    push_cast
    ring
  rw [hid] at hlower
  exact hlower.trans hupper

/-- End-to-end finite forest semantics from actual rods and actual arcs.
The only premises after the two finite Boolean checks are geometric
facts that the covering-to-graph classification must supply. -/
theorem forest_rod_lower {n e b m r t : ℕ}
    (edges : Fin e → Fin n × Fin n)
    (anchorPairs : Fin m → Fin n × Fin n) (pairs : Fin m → ℕ × ℕ)
    (rows : Fin r → Row n e m)
    (table : Fin t → Energy.Analytic.Exact.CosineBoxCertificate.TrigRow)
    (tree : ForestTree b r m t)
    (hrows : ∀ k, (rows k).check edges anchorPairs = true)
    (htable : tableCheck table = true)
    (htree : tree.check pairs (fun k => (rows k).coefficient) table (initialBox b) = true)
    (z : Fin n → Point) (g : Fin b → ℝ) (s : ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ (gapCap : ℝ))
    (hsum : ∑ i, g i = 2*Real.pi)
    (hrods : ∀ k, sqDist (z (edges k).1) (z (edges k).2) ≤ s^2)
    (harcs : ∀ k, sqDist (z (anchorPairs k).1) (z (anchorPairs k).2) =
      2*(1-Real.cos (segmentSumR g (pairs k).1 (pairs k).2))) :
    (target : ℝ) < s^2 := by
  exact full_domain_rod_lower pairs (fun k => (rows k).coefficient) table tree
    htable htree g s hg hsum (fun k =>
      (rows k).sound edges anchorPairs pairs (hrows k) z g s hrods harcs)

end DiskCovering.N12.Lower.Residual
