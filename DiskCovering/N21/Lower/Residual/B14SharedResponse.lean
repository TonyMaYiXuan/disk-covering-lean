module

public import DiskCovering.N21.Lower.Residual.B14K7Network
meta import DiskCovering.N21.Lower.Residual.B14K7Network
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block000
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block000
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block001
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block001
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block002
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block002
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block003
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block003
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block004
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block004
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block005
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block005
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block006
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block006
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block007
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block007
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block008
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block008
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block009
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block009
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block010
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block010
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block011
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block011
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block012
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block012
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block013
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block013
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block014
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block014
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block015
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block015
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block016
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block016
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block017
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block017
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block018
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block018
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block019
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block019
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block020
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block020
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block021
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block021
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block022
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block022
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block023
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block023
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block024
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block024
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block025
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block025
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block026
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block026
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block027
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block027
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block028
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block028
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block029
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block029
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block030
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block030
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block031
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block031
public import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block032
meta import DiskCovering.N21.Lower.Residual.B14SharedChecks.Block032

@[expose] public section

/-! Checked sharing across different kernels on the same fourteen physical
anchors. Every original key remains present. Each shared response is the
coordinatewise minimum of its source responses, so the same closed-domain
lower bound serves every member with its own original 50-rod budget. -/
namespace DiskCovering.N21.Lower.Residual.B14SharedResponse
open Energy.Graph (weightedEnergy)
open scoped BigOperators
open DiskCovering.N21.Lower.Residual.B14K7Data B14RoleChecks.B14K7Data

def first : Fin 19800 := 4949
def second : Fin 19800 := 9899
def uses (j : Fin 19800) : Bool := decide (j = first ∨ j = second)

def response (k : Fin 91) : ℚ :=
  DiskCovering.N21.Lower.Residual.B14SharedData.response (DiskCovering.N21.Lower.Residual.B14SharedData.selected first) k

def angles : DiskCovering.N21.Lower.Residual.AngleEnergy.Data 14 14 91 := DiskCovering.N21.Lower.Residual.B14Common.angles response

theorem shared_check (i : Fin 16879) : DiskCovering.N21.Lower.Residual.B14SharedChecks.check i = true := by
  apply DiskCovering.N21.Lower.Residual.B14SharedChecks.checked_of_blocks _ i
  intro s
  fin_cases s
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block0_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block1_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block2_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block3_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block4_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block5_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block6_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block7_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block8_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block9_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block10_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block11_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block12_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block13_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block14_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block15_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block16_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block17_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block18_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block19_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block20_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block21_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block22_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block23_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block24_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block25_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block26_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block27_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block28_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block29_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block30_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block31_checked
  · exact DiskCovering.N21.Lower.Residual.B14SharedChecks.block32_checked

set_option maxHeartbeats 0 in
theorem payload_checked : DiskCovering.N21.Lower.Residual.B14SharedData.payloadCheck = true := by native_decide

set_option maxHeartbeats 0 in
theorem membership : ∀ j : Fin 19800,
    j.val ∈ (DiskCovering.N21.Lower.Residual.B14SharedData.members.getD (DiskCovering.N21.Lower.Residual.B14SharedData.selected j).val #[]).toList := by
  native_decide

theorem two_sources_same_group : DiskCovering.N21.Lower.Residual.B14SharedData.selected first = DiskCovering.N21.Lower.Residual.B14SharedData.selected second := by
  native_decide

theorem distinct_networks :
    word first = word second ∧
    (∃ k, rods first k ≠ rods second k) ∧ (∃ k, weights first k ≠ weights second k) := by
  native_decide

private theorem fold_min_le (xs : List ℕ) (a : ℕ) : xs.foldl min a ≤ a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons b xs ih =>
      exact (ih (min a b)).trans (Nat.min_le_left a b)

private theorem fold_min_le_member (xs : List ℕ) (a q : ℕ) (h : q ∈ xs) :
    xs.foldl min a ≤ q := by
  induction xs generalizing a with
  | nil => simp only [List.not_mem_nil] at h
  | cons b xs ih =>
      rcases List.mem_cons.mp h with hqb | h
      · subst q
        exact (fold_min_le xs (min a b)).trans (Nat.min_le_right a b)
      · exact ih (min a b) h

/-- Dominance is proved for arbitrary member values. This proof replaces
19800 repeated coefficient-comparison gates and permits identified pins. -/
theorem response_le (j : Fin 19800) (k : Fin 91) :
    DiskCovering.N21.Lower.Residual.B14SharedData.response (DiskCovering.N21.Lower.Residual.B14SharedData.selected j) k ≤ DiskCovering.N21.Lower.Residual.B14K7Data.response j k := by
  let s := DiskCovering.N21.Lower.Residual.B14SharedData.selected j
  let rows := (DiskCovering.N21.Lower.Residual.B14SharedData.members.getD s.val #[]).toList.map fun q =>
    if h : q < 19800 then DiskCovering.N21.Lower.Residual.B14K7Data.responseNumerators ⟨q,h⟩ else #[]
  have hr : DiskCovering.N21.Lower.Residual.B14K7Data.responseNumerators j ∈ rows := by
    apply List.mem_map.mpr
    refine ⟨j.val,membership j,?_⟩
    simp only [dite_eq_left j.isLt]
  have hm : (DiskCovering.N21.Lower.Residual.B14K7Data.responseNumerators j).getD k.val 0 ∈
      rows.map (fun row => row.getD k.val 0) :=
    List.mem_map.mpr ⟨DiskCovering.N21.Lower.Residual.B14K7Data.responseNumerators j,hr,rfl⟩
  have hmin := fold_min_le_member _ ((rows.headD #[]).getD k.val 0) _ hm
  have hn : (DiskCovering.N21.Lower.Residual.B14SharedData.responseNumerators s).getD k.val 0 ≤
      (DiskCovering.N21.Lower.Residual.B14K7Data.responseNumerators j).getD k.val 0 := by
    simpa [DiskCovering.N21.Lower.Residual.B14SharedData.responseNumerators,rows] using hmin
  unfold DiskCovering.N21.Lower.Residual.B14SharedData.response DiskCovering.N21.Lower.Residual.B14K7Data.response
  exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (by norm_num)

/-- Conductances change the energy, not the common fourteen-anchor chart. -/
private theorem point_independent (c d : Fin 91 → ℚ) :
    DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14Common.angles c) =
      DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14Common.angles d) := rfl

private theorem energy_contradiction (j : Fin 19800) (x : Fin 14 → ℝ)
    (hlower : ((DiskCovering.N21.Lower.Residual.B14Common.U ^ 2 : ℚ) : ℝ) <
      weightedEnergy DiskCovering.N21.Lower.Residual.B14Common.pairs
        (fun k => (DiskCovering.N21.Lower.Residual.B14SharedData.response (DiskCovering.N21.Lower.Residual.B14SharedData.selected j) k : ℝ))
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14Common.angles
          (DiskCovering.N21.Lower.Residual.B14SharedData.response (DiskCovering.N21.Lower.Residual.B14SharedData.selected j))) x))
    (z : Fin 47 → Point) (ρ : ℝ) (hρ : 0 ≤ ρ) (hsmall : ρ ≤ (DiskCovering.N21.Lower.Residual.B14Common.U : ℝ))
    (hanchor : ∀ k,
      sqDist (z (anchor (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1)) (z (anchor (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2)) =
      sqDist (DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14K7Data.angles j) x (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1)
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14K7Data.angles j) x (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2))
    (hrods : ∀ k, sqDist (z (rods j k).1) (z (rods j k).2) ≤ ρ ^ 2) : False := by
  have hupper := DiskCovering.N21.Lower.Residual.B14K7Network.energy_le j z (ρ ^ 2) hrods
  have heq : weightedEnergy DiskCovering.N21.Lower.Residual.B14Common.pairs
      (fun k => (DiskCovering.N21.Lower.Residual.B14SharedData.response (DiskCovering.N21.Lower.Residual.B14SharedData.selected j) k : ℝ))
      (DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14Common.angles
        (DiskCovering.N21.Lower.Residual.B14SharedData.response (DiskCovering.N21.Lower.Residual.B14SharedData.selected j))) x) =
      weightedEnergy DiskCovering.N21.Lower.Residual.B14Common.pairs
        (fun k => (DiskCovering.N21.Lower.Residual.B14SharedData.response (DiskCovering.N21.Lower.Residual.B14SharedData.selected j) k : ℝ))
        (fun i => z (anchor i)) := by
    unfold weightedEnergy
    apply Finset.sum_congr rfl
    intro k _
    apply congrArg (fun distance : ℝ =>
      (DiskCovering.N21.Lower.Residual.B14SharedData.response (DiskCovering.N21.Lower.Residual.B14SharedData.selected j) k : ℝ) * distance)
    have hp := congrFun (point_independent
      (DiskCovering.N21.Lower.Residual.B14SharedData.response (DiskCovering.N21.Lower.Residual.B14SharedData.selected j)) (DiskCovering.N21.Lower.Residual.B14K7Data.response j)) x
    exact (congrArg (fun p : Fin 14 → Point =>
      sqDist (p (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1) (p (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2)) hp).trans
        (hanchor k).symm
  rw [heq] at hlower
  have hmono : weightedEnergy DiskCovering.N21.Lower.Residual.B14Common.pairs
      (fun k => (DiskCovering.N21.Lower.Residual.B14SharedData.response (DiskCovering.N21.Lower.Residual.B14SharedData.selected j) k : ℝ))
      (fun i => z (anchor i)) ≤
      weightedEnergy DiskCovering.N21.Lower.Residual.B14Common.pairs (fun k => (DiskCovering.N21.Lower.Residual.B14K7Data.response j k : ℝ))
        (fun i => z (anchor i)) := by
    apply Finset.sum_le_sum
    intro k _
    have hw : (DiskCovering.N21.Lower.Residual.B14SharedData.response (DiskCovering.N21.Lower.Residual.B14SharedData.selected j) k : ℝ) ≤
        (DiskCovering.N21.Lower.Residual.B14K7Data.response j k : ℝ) := by
      exact_mod_cast response_le j k
    apply mul_le_mul_of_nonneg_right hw
    unfold sqDist
    positivity
  have hsquare : ρ ^ 2 ≤ ((DiskCovering.N21.Lower.Residual.B14Common.U ^ 2 : ℚ) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ hρ hsmall 2
  exact (not_lt_of_ge hsquare) (hlower.trans_le (hmono.trans hupper))

/-- All 19800 original cases, including every cross-vertex pair of the
closed capped simplex, use their selected shared response. -/
theorem not_realizable_capped (j : Fin 19800) (x : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ (DiskCovering.N21.Lower.Residual.CappedMatrix.cap : ℝ))
    (hs : ∑ i, x i = 1) (z : Fin 47 → Point) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ (DiskCovering.N21.Lower.Residual.B14Common.U : ℝ))
    (hanchor : ∀ k,
      sqDist (z (anchor (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1)) (z (anchor (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2)) =
      sqDist (DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14K7Data.angles j) x (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1)
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14K7Data.angles j) x (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2))
    (hrods : ∀ k, sqDist (z (rods j k).1) (z (rods j k).2) ≤ ρ ^ 2) : False :=
  energy_contradiction j x (DiskCovering.N21.Lower.Residual.B14SharedChecks.sound _ (shared_check _) x hx hc hs)
    z ρ hρ hsmall hanchor hrods

private def specialCoefficientCheck : Bool :=
  let nums := DiskCovering.N21.Lower.Residual.B14SharedData.responseNumerators (DiskCovering.N21.Lower.Residual.B14SharedData.selected first)
  DiskCovering.N21.Lower.Residual.AngleEnergy.checkCoefficients (DiskCovering.N21.Lower.Residual.B14Common.angles
    (fun k => (nums.getD k.val 0 : ℚ) / 10000000000000000))

set_option maxHeartbeats 0 in
private theorem specialCoefficient_checked : specialCoefficientCheck = true := by native_decide

private theorem checkShape_of_taylor {n a e : ℕ} (d : DiskCovering.N21.Lower.Residual.AngleEnergy.Data n a e)
    (checked : DiskCovering.N21.Lower.Residual.AngleEnergy.checkTaylor d = true) : DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape d = true := by
  simp only [DiskCovering.N21.Lower.Residual.AngleEnergy.checkTaylor, decide_eq_true_eq] at checked
  simp only [DiskCovering.N21.Lower.Residual.AngleEnergy.checkShape, decide_eq_true_eq]
  exact ⟨fun k => (checked.1 k).2, checked.2⟩

/-- Preserve the inherited 4949/9899 stronger, uncapped-simplex outlet.
The actual array is materialized once in its finite coefficient gate. -/
theorem angle_check : DiskCovering.N21.Lower.Residual.AngleEnergy.check angles = true := by
  have hcoeff := specialCoefficient_checked
  unfold specialCoefficientCheck at hcoeff
  have hn (k : Fin 91) : 0 ≤ response k := by
    unfold response DiskCovering.N21.Lower.Residual.B14SharedData.response
    positivity
  have htaylor : DiskCovering.N21.Lower.Residual.AngleEnergy.checkTaylor angles = true := DiskCovering.N21.Lower.Residual.B14Common.taylor_check response hn
  exact DiskCovering.N21.Lower.Residual.AngleEnergy.check_of_parts angles (checkShape_of_taylor angles htaylor) hcoeff

theorem not_realizable (j : Fin 19800) (hj : uses j = true) (x : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) (z : Fin 47 → Point) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ (DiskCovering.N21.Lower.Residual.B14Common.U : ℝ))
    (hanchor : ∀ k,
      sqDist (z (anchor (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1)) (z (anchor (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2)) =
      sqDist (DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14K7Data.angles j) x (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1)
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (DiskCovering.N21.Lower.Residual.B14K7Data.angles j) x (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2))
    (hrods : ∀ k, sqDist (z (rods j k).1) (z (rods j k).2) ≤ ρ ^ 2) : False := by
  have hselected : DiskCovering.N21.Lower.Residual.B14SharedData.selected j = DiskCovering.N21.Lower.Residual.B14SharedData.selected first := by
    change decide (j = first ∨ j = second) = true at hj
    rcases of_decide_eq_true hj with rfl | rfl
    · rfl
    · exact two_sources_same_group.symm
  apply energy_contradiction j x _ z ρ hρ hsmall hanchor hrods
  rw [hselected]
  exact DiskCovering.N21.Lower.Residual.AngleEnergy.sound angles angle_check x hx hs
end DiskCovering.N21.Lower.Residual.B14SharedResponse
