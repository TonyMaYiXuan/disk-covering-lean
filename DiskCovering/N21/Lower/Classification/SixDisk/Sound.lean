module

public import DiskCovering.N21.Lower.Classification.SixDisk.Data
meta import DiskCovering.N21.Lower.Classification.SixDisk.Data

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.SixDisk
open Energy.Graph (weightedEnergy)

open scoped BigOperators
open Energy.Analytic.Exact.CosineBoxCertificate

/-- The trigonometric pool and the closed-domain tree have separate actual
checks.  This assembled predicate keeps the original semantic boundary. -/
def angleCheck (response : Fin 15 → ℚ) (table : List TrigRow) (tree : Tree 5) : Bool :=
  tableCheck table && tree.checkCached table (Data.terms response)
    0 Data.budget Data.target Data.initial

theorem angleCheck_eq (response : Fin 15 → ℚ) (table : List TrigRow) (tree : Tree 5) :
    angleCheck response table tree =
      (tableCheck table && tree.check table (Data.terms response)
        0 Data.budget Data.target Data.initial) := by
  rw [angleCheck,Energy.Analytic.Exact.CosineBoxCertificate.Tree.checkCached_eq]

noncomputable def angle (d : Fin 5 → ℝ) (i : Fin 6) : ℝ :=
  (i.val : ℝ) * (Data.cap : ℝ) - ∑ h : Fin 5, if h.val < i.val then d h else 0

noncomputable def point (d : Fin 5 → ℝ) (i : Fin 6) : Point :=
  (Real.cos (angle d i), Real.sin (angle d i))

theorem prefix_difference (d : Fin 5 → ℝ) (i j : Fin 6) (hij : i.val ≤ j.val) :
    (∑ h : Fin 5, if h.val < j.val then d h else 0) -
      (∑ h : Fin 5, if h.val < i.val then d h else 0) =
      Exact.Interval.GapAngleBox.segmentSumR d i.val j.val := by
  rw [← Finset.sum_sub_distrib]
  unfold Exact.Interval.GapAngleBox.segmentSumR
  apply Finset.sum_congr rfl
  intro h _
  change ((if h.val < j.val then d h else 0) - (if h.val < i.val then d h else 0)) =
    (if i.val ≤ h.val ∧ h.val < j.val then d h else 0)
  by_cases hi : h.val < i.val
  · have hj : h.val < j.val := lt_of_lt_of_le hi hij
    simp [hi,hj]
  · by_cases hj : h.val < j.val
    · have hh : i.val ≤ h.val ∧ h.val < j.val := ⟨by omega,hj⟩
      simp [hi,hj,hh]
    · simp [hi,hj]

theorem pairs_order : ∀ k : Fin 15, (Data.pairs k).1.val ≤ (Data.pairs k).2.val := by
  native_decide

theorem phase_identity (response : Fin 15 → ℚ) (d : Fin 5 → ℝ) (k : Fin 15) :
    angle d (Data.pairs k).2 - angle d (Data.pairs k).1 =
      (Data.terms response k).phase d := by
  have hp := prefix_difference d (Data.pairs k).1 (Data.pairs k).2 (pairs_order k)
  unfold angle Energy.Analytic.Exact.CosineBoxCertificate.Term.phase Data.terms
  push_cast
  rw [Nat.cast_sub (pairs_order k)]
  linarith [hp]

theorem energy_identity (response : Fin 15 → ℚ) (d : Fin 5 → ℝ) :
    weightedEnergy Data.pairs (fun k => (response k : ℝ)) (point d) =
      energy (Data.terms response) d := by
  unfold weightedEnergy energy
  apply Finset.sum_congr rfl
  intro k _
  simp only [point, Residual.AngleEnergy.circle_distance]
  rw [phase_identity response d k]
  simp only [Data.terms,Rat.cast_mul,Rat.cast_ofNat]
  ring

theorem angle_lower (response : Fin 15 → ℚ) (table : List TrigRow) (tree : Tree 5)
    (hc : angleCheck response table tree = true)
    (d : Fin 5 → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : ∑ i, d i ≤ (Data.budget : ℝ)) :
    (25 : ℝ) / 81 < weightedEnergy Data.pairs (fun k => (response k : ℝ)) (point d) := by
  rw [angleCheck_eq] at hc
  have hbox : Data.initial.Contains d := by
    intro i
    change (↑(0 : ℚ) : ℝ) ≤ d i ∧ d i ≤ (Data.budget : ℝ)
    rw [Rat.cast_zero]
    refine ⟨hd i,?_⟩
    have hcoord : d i ≤ ∑ j, d j :=
      Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)
    exact hcoord.trans hs
  have hsum0 : (0 : ℝ) ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ => hd i)
  have hcurv : ∀ k y, y ∈ Set.Icc ((Data.terms response k).domainLo : ℝ)
      (Data.terms response k).domainHi →
      ((Data.terms response k).curvature : ℝ) ≤ Real.cos y := by
    intro k y _
    simpa only [Data.terms, Rat.cast_neg, Rat.cast_one] using Real.neg_one_le_cos y
  have checks := Bool.and_eq_true_iff.mp hc
  have h := tree.sound table (Data.terms response) 0 Data.budget Data.target
    checks.1 hcurv Data.initial checks.2 d hbox
    (by simpa only [Rat.cast_zero] using hsum0) hs
  rw [← energy_identity] at h
  norm_num [Data.target] at h ⊢
  exact h

/-- Physical labels are consumed after the entire continuous angle domain
has been proved. The anchors may share any common rotation/reflection. -/
theorem network_not_realizable {n r : ℕ} (network : Residual.Network.Certificate n r)
    (anchor : Fin 6 → Fin n) (response : Fin 15 → ℚ)
    (hlower : network.lower = Residual.Network.edgeMatrix
      (fun k => (anchor (Data.pairs k).1, anchor (Data.pairs k).2)) response)
    (hnetwork : Residual.Network.check network = true)
    (table : List TrigRow) (tree : Tree 5) (hc : angleCheck response table tree = true)
    (d : Fin 5 → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : ∑ i, d i ≤ (Data.budget : ℝ))
    (z : Fin n → Point) (ρ : ℝ) (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 5 / 9)
    (hanchor : ∀ k,
      sqDist (z (anchor (Data.pairs k).1)) (z (anchor (Data.pairs k).2)) =
      sqDist (point d (Data.pairs k).1) (point d (Data.pairs k).2))
    (hrods : ∀ k, sqDist (z (network.edges k).1) (z (network.edges k).2) ≤ ρ ^ 2) :
    False := by
  have hupper := Residual.Network.sound network hnetwork z (ρ ^ 2) hrods
  have hlow := angle_lower response table tree hc d hd hs
  have heq : Energy.Graph.networkEnergy (Residual.Network.castMat network.lower) z =
      weightedEnergy Data.pairs (fun k => (response k : ℝ)) (point d) := by
    rw [hlower,Residual.Network.edgeMatrix_cast,Energy.Graph.networkEnergy_edgeNetwork]
    unfold weightedEnergy
    apply Finset.sum_congr rfl
    intro k _
    rw [hanchor k]
  rw [heq] at hupper
  have hsquare : ρ ^ 2 ≤ (25 : ℝ) / 81 := by
    calc
      ρ ^ 2 ≤ (5 / 9 : ℝ) ^ 2 := pow_le_pow_left₀ hρ hsmall 2
      _ = (25 : ℝ) / 81 := by norm_num
  exact (not_lt_of_ge hsquare) (hlow.trans_le hupper)

end DiskCovering.N21.Lower.Classification.SixDisk
