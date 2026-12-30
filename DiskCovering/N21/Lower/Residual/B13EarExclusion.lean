module

public import DiskCovering.N21.Lower.Residual.B13EarExclusion.Source
meta import DiskCovering.N21.Lower.Residual.B13EarExclusion.Source
public import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block000
meta import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block000
public import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block001
meta import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block001
public import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block002
meta import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block002
public import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block003
meta import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block003
public import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block004
meta import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block004
public import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block005
meta import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block005
public import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block006
meta import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block006
public import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block007
meta import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block007
public import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block008
meta import DiskCovering.N21.Lower.Residual.B13EarExclusion.Block008
public import DiskCovering.N21.Lower.Classification.GuardWords
meta import DiskCovering.N21.Lower.Classification.GuardWords

@[expose] public section


namespace DiskCovering.N21.Lower.Residual.B13EarExclusion
open Energy.Graph (weightedEnergy)

open scoped BigOperators
open DiskCovering.N21.Lower.Residual.B13EarData

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem input_shape : codes.size = 1113 ∧ sourceWeights.size = 43 ∧
    assignment.size = 1113 ∧ sourceIndices.size = 1113 ∧ roleTable.size = 62 := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maps_complete : ∀ w : Fin 7 → Fin 4,
    (∑ i, (w i).val) = 13 → 0 < (w 0).val →
    6 ≤ (Finset.univ.filter (fun i => 0 < (w i).val)).card →
    ∃ j : Fin 1113, ∀ i, steps j i = (w i).val := by
  intro w hs hzero hp
  exact Classification.GuardWords.Ear.complete (fun i=>(w i).val)
    (fun i=>(w i).isLt) ⟨hs,hp,hzero⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maps_valid : ∀ j : Fin 1113,
    (∑ i, steps j i) = 13 ∧ 0 < steps j 0 ∧
    (∀ i, steps j i < 4) ∧
    6 ≤ (Finset.univ.filter (fun i => 0 < steps j i)).card := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The final witness is incident to exactly the genuine ear (6,0,1),
on the same physical ring labels as the seven supported IIO faces. -/
theorem ear_rods_binding : ∀ j : Fin 1113,
    rods j 35 = (19, 40) ∧ rods j 36 = (13, 40) ∧
      rods j 37 = (14, 40) := by
  native_decide

/-- Every original index is included in one bounded evaluation chunk. -/
theorem source_check_all (s : Fin 62) : DiskCovering.N21.Lower.Residual.Network.check (roleCertificate s) = true := by
  have h : (List.finRange 1).all sourceBlockCheck = true := by
    apply List.all_eq_true.mpr
    intro i _
    fin_cases i
    · exact source_block_0
  unfold sourceBlockCheck at h
  rw [Exact.Certificate.FiniteBucketCheck.check_all] at h
  have hc := (List.all_eq_true.mp h) s (List.mem_finRange s)
  exact (Bool.and_eq_true_iff.mp hc).2

/-- Every original index is included in one bounded evaluation chunk. -/
theorem actual_check_all (j : Fin 1113) : actualCheck j = true := by
  have h : (List.finRange 9).all actualBlockCheck = true := by
    apply List.all_eq_true.mpr
    intro i _
    fin_cases i
    · exact actual_block_0
    · exact actual_block_1
    · exact actual_block_2
    · exact actual_block_3
    · exact actual_block_4
    · exact actual_block_5
    · exact actual_block_6
    · exact actual_block_7
    · exact actual_block_8
  unfold actualBlockCheck at h
  rw [Exact.Certificate.FiniteBucketCheck.check_all] at h
  have hc := (List.all_eq_true.mp h) j (List.mem_finRange j)
  exact hc

theorem actual_taylor_check (j : Fin 1113) : DiskCovering.N21.Lower.Residual.AngleEnergy.checkTaylor (angles j) = true := by
  apply DiskCovering.N21.Lower.Residual.AngleEnergy.checkTaylor_of_shape (angles j)
    (DiskCovering.N21.Lower.Residual.B13SeparatorData.shape_check (response j))
  intro p
  change (responseNums j p : ℚ) / 10000000000000000 ≥ 0
  exact div_nonneg (by positivity) (by norm_num)

theorem actual_quadratic_check (j : Fin 1113) :
    DiskCovering.N21.Lower.Residual.QuadraticWitness.check (witness j) (DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix (angles j))
      (angles j).target (angles j).margin = true := by
  have h := arithmetic_of_check j (actual_check_all j)
  have he : DiskCovering.N21.Lower.Residual.B13Integer.matrix (responseNums j) = DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix (angles j) :=
    DiskCovering.N21.Lower.Residual.B13Integer.matrix_eq (responseNums j)
  change DiskCovering.N21.Lower.Residual.QuadraticWitness.check (witness j) (DiskCovering.N21.Lower.Residual.B13Integer.matrix (responseNums j))
    (angles j).target (angles j).margin = true at h
  rwa [he] at h

/-- The same physical placement realizes the checked role graph. All
responsibility angles lie in the original full closed simplex. -/
theorem not_realizable (j : Fin 1113) (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (z : Fin 41 → Point) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ (DiskCovering.N21.Lower.Residual.B13SeparatorData.U : ℝ))
    (hanchor : ∀ k,
      sqDist (z (anchor (DiskCovering.N21.Lower.Residual.B13SeparatorData.pairs k).1))
        (z (anchor (DiskCovering.N21.Lower.Residual.B13SeparatorData.pairs k).2)) =
      sqDist (DiskCovering.N21.Lower.Residual.AngleEnergy.point (angles j) x (DiskCovering.N21.Lower.Residual.B13SeparatorData.pairs k).1)
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (angles j) x (DiskCovering.N21.Lower.Residual.B13SeparatorData.pairs k).2))
    (hrods : ∀ k, sqDist (z (rods j k).1) (z (rods j k).2) ≤ ρ ^ 2) :
    False := by
  have hu := response_upper j (actual_check_all j) (source_check_all (sourceIndex j))
    z (ρ ^ 2) hrods
  have heq : weightedEnergy DiskCovering.N21.Lower.Residual.B13SeparatorData.pairs (fun p => (response j p : ℝ))
      (fun i => z (anchor i)) =
      weightedEnergy DiskCovering.N21.Lower.Residual.B13SeparatorData.pairs (fun p => (response j p : ℝ))
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (angles j) x) := by
    unfold weightedEnergy
    apply Finset.sum_congr rfl
    intro p _
    rw [hanchor p]
  rw [heq] at hu
  have hl := (DiskCovering.N21.Lower.Residual.QuadraticWitness.sound (witness j) (DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix (angles j))
    (angles j).target (angles j).margin (actual_quadratic_check j)
    x hx hs (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)).trans_le
      (DiskCovering.N21.Lower.Residual.AngleEnergy.lower_bound (angles j) (actual_taylor_check j) x hx hs)
  have he : ((DiskCovering.N21.Lower.Residual.B13SeparatorData.U ^ 2 : ℚ) : ℝ) < ρ ^ 2 := hl.trans_le hu
  have hsquare : ρ ^ 2 ≤ ((DiskCovering.N21.Lower.Residual.B13SeparatorData.U ^ 2 : ℚ) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ hρ hsmall 2
  exact (not_lt_of_ge hsquare) he

end DiskCovering.N21.Lower.Residual.B13EarExclusion
