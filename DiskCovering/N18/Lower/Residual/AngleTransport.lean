module

public import DiskCovering.N18.Lower.Classification.CensusAngles
public import DiskCovering.N18.Lower.Exact.MatrixComparison
public import DiskCovering.Geometry.Basic.CyclicRepresentative

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.Forest.CensusDomain
open Classification.Census

/-- Inverse image of a target anchor.  Under reflection, q_i maps to the
owner image of i+1, so the inverse is shift-1-j, not shift-j. -/
def anchorPreimage (B : Nat) (hB : 0 < B) (shift : Nat) (reflected : Bool)
    (j : Fin B) : Fin B :=
  ⟨(if reflected then shift+B-1-j.val else j.val+B-shift)%B, Nat.mod_lt _ hB⟩

def phaseWrap (B : Nat) (hB : 0 < B) (shift : Nat) (reflected : Bool)
    (j : Fin B) : Int :=
  let i := anchorPreimage B hB shift reflected j
  let zero := anchorPreimage B hB shift reflected ⟨0,hB⟩
  if reflected then (if zero.val < i.val then 1 else 0)
  else (if i.val < zero.val then 1 else 0)

/-- The target cut starts at the inverse image of anchor zero. The
certificate's shift is on owners, while the common frame starts on pins. -/
def anchorFrame (B : Nat) (hB : 0 < B) (shift : Nat) (reflected : Bool) :
    Geometry.Rod.BoundaryPhase.CyclicMap B :=
  ⟨anchorPreimage B hB shift reflected ⟨0, hB⟩, reflected⟩

theorem anchorFrame_index {B shift : Nat} (hB : 0 < B) (hs : shift < B)
    (reflected : Bool) (j : Fin B) :
    (anchorFrame B hB shift reflected).index j.val =
      (anchorPreimage B hB shift reflected j).val := by
  have hj := j.isLt
  cases reflected
  · simp only [anchorFrame, Geometry.Rod.BoundaryPhase.CyclicMap.index, anchorPreimage, Bool.false_eq_true,
      ite_false, Nat.zero_add, Nat.mod_add_mod]
    rw [show B - shift + j.val = j.val + B - shift by omega]
  · simp only [anchorFrame, Geometry.Rod.BoundaryPhase.CyclicMap.index, anchorPreimage, ite_true, Nat.sub_zero]
    by_cases h : shift = 0
    · subst shift
      simp only [Nat.zero_add]
      rw [Nat.mod_eq_of_lt (show B - 1 < B by omega),
        show B - 1 + B - j.val = (B - 1 - j.val) + B by omega, Nat.add_mod_right]
    · rw [show shift + B - 1 = (shift - 1) + B by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show shift - 1 < B by omega)]

private theorem phaseWrap_eq {B shift : Nat} (hB : 0 < B) (hs : shift < B)
    (reflected : Bool) (j : Fin B) :
    phaseWrap B hB shift reflected j =
      if reflected then (if (anchorFrame B hB shift reflected).shift.val < j.val then 1 else 0)
      else (if B ≤ (anchorFrame B hB shift reflected).shift.val + j.val then 1 else 0) := by
  let m := anchorFrame B hB shift reflected
  have ho := m.shift.isLt
  have hj := j.isLt
  have hr : m.reversed = reflected := rfl
  dsimp only [phaseWrap]
  rw [← anchorFrame_index hB hs reflected j]
  change (if reflected then (if m.shift.val < m.index j.val then 1 else 0)
    else (if m.index j.val < m.shift.val then 1 else 0)) = _
  change _ = if reflected then (if m.shift.val < j.val then 1 else 0)
    else (if B ≤ m.shift.val + j.val then 1 else 0)
  rw [Geometry.Rod.BoundaryPhase.CyclicMap.index, hr]
  cases reflected
  · simp only [Bool.false_eq_true, ite_false]
    by_cases h : B ≤ m.shift.val + j.val
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show m.shift.val + j.val - B < B by omega),
        ite_eq_left (show m.shift.val + j.val - B < m.shift.val by omega), ite_eq_left h]
    · rw [Nat.mod_eq_of_lt (show m.shift.val + j.val < B by omega),
        ite_eq_right (show ¬ m.shift.val + j.val < m.shift.val by omega), ite_eq_right h]
  · simp only [ite_true]
    by_cases h : m.shift.val < j.val
    · rw [Nat.mod_eq_of_lt (show m.shift.val + B - j.val < B by omega),
        ite_eq_left (show m.shift.val < m.shift.val + B - j.val by omega), ite_eq_left h]
    · rw [show m.shift.val + B - j.val = (m.shift.val - j.val) + B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show m.shift.val - j.val < B by omega),
        ite_eq_right (show ¬ m.shift.val < m.shift.val - j.val by omega), ite_eq_right h]

def liftTheta {B : Nat} (hB : 0 < B) (θ : Fin B → ℝ) (j : Nat) : ℝ :=
  θ ⟨j % B, Nat.mod_lt _ hB⟩

theorem liftTheta_apply {B : Nat} (hB : 0 < B) (θ : Fin B → ℝ) (i : Fin B) :
    liftTheta hB θ i.val = θ i := by
  unfold liftTheta
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

noncomputable def transportedTheta (B : Nat) (hB : 0 < B) (shift : Nat) (reflected : Bool)
    (θ : Fin B → ℝ) (j : Fin B) : ℝ :=
  (anchorFrame B hB shift reflected).turn (liftTheta hB θ) j.val

theorem transportedTheta_zero (B : Nat) (hB : 0 < B) (shift : Nat) (reflected : Bool)
    (θ : Fin B → ℝ) : transportedTheta B hB shift reflected θ ⟨0,hB⟩ = 0 :=
  (anchorFrame B hB shift reflected).turn_zero _

def transportedBound (B : Nat) (hB : 0 < B) (shift : Nat) (reflected : Bool)
    (M : IntDBM B) (i j : Fin B) : ℚ :=
  let u := anchorPreimage B hB shift reflected i
  let v := anchorPreimage B hB shift reflected j
  ((if reflected then M v u else M u v : Int) +
    100000*(phaseWrap B hB shift reflected j-phaseWrap B hB shift reflected i) : ℚ)/100000

private theorem common_bound_eq {B shift : Nat} (hB : 0 < B) (hs : shift < B)
    (reflected : Bool) (M : IntDBM B) (i j : Fin B) :
    Geometry.Basic.CyclicRepresentative.bound (anchorFrame B hB shift reflected)
      (fun u v => (M u v : ℚ) / 100000) i j =
        transportedBound B hB shift reflected M i j := by
  have pins (k : Fin B) :
      Geometry.Basic.CyclicRepresentative.sourceAnchor (anchorFrame B hB shift reflected) k =
        anchorPreimage B hB shift reflected k := Fin.ext (anchorFrame_index hB hs reflected k)
  have wrap (k : Fin B) : Geometry.Basic.CyclicRepresentative.wrap (anchorFrame B hB shift reflected) k =
      (phaseWrap B hB shift reflected k : ℚ) := by
    rw [phaseWrap_eq hB hs]
    cases reflected <;> simp [Geometry.Basic.CyclicRepresentative.wrap, anchorFrame]
    split_ifs with h <;> simp_all [Nat.not_le.mpr]
  unfold Geometry.Basic.CyclicRepresentative.bound transportedBound
  rw [pins, pins, wrap, wrap]
  cases reflected <;> simp [anchorFrame] <;> ring

theorem transportedBound_sound {B shift : Nat} (hB : 0 < B) (hs : shift < B)
    (reflected : Bool)
    {M : IntDBM B} {θ : Fin B → ℝ}
    (hm : M.Contains (fun i => 100000*θ i)) (i j : Fin B) :
    transportedTheta B hB shift reflected θ j - transportedTheta B hB shift reflected θ i ≤
      (transportedBound B hB shift reflected M i j : ℝ) := by
  rw [← common_bound_eq hB hs]
  apply Geometry.Basic.CyclicRepresentative.difference_le_bound
  intro u v
  have h := hm u v
  push_cast
  linarith

def transportedMatrixCheck {B : Nat} (hB : 0 < B) (shift : Nat) (reflected : Bool)
    (M : IntDBM B) (target : Fin B → Fin B → ℚ) : Bool :=
  DiskCovering.N18.Lower.Exact.MatrixComparison.check M target (transportedBound B hB shift reflected)

theorem transportedMatrixCheck_spec {B : Nat} (hB : 0 < B) (shift : Nat) (reflected : Bool)
    (M : IntDBM B) (target : Fin B → Fin B → ℚ) :
    transportedMatrixCheck hB shift reflected M target = true ↔
      ∀ i j, transportedBound B hB shift reflected M i j ≤ target i j := by
  simp only [transportedMatrixCheck, DiskCovering.N18.Lower.Exact.MatrixComparison.check, decide_eq_true_eq]

end DiskCovering.N18.Lower.Residual.Forest.CensusDomain
