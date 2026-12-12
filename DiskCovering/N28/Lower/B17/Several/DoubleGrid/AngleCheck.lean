module

public import DiskCovering.N28.Lower.B17.Several.DoubleGrid.Transitions
meta import DiskCovering.N28.Lower.B17.Several.DoubleGrid.Transitions

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.DoubleGrid.Double
open DiskCovering.N28.Lower.B17.OneEar (Cell Angle r R S t next lowerBox upperBox legFee)
open B16.OwnerCaps.Radial.Grid (read num upperA)
open Minimality.ThreeFan (L)
open DiskCovering.N28.Lower.B17.RadialArc (edge)

def sineRight (a : Angle):= DiskCovering.N28.Lower.B17.OneEar.sn (⟨min 2047 (a.val+1),by omega⟩ : Angle)
theorem right_sines : ∀ a : Angle,sineRight a≤L (next a):=by native_decide

def accepts (b : Box) (a : Angle):Prop:=
  arg b 7<t a ∨ 4<lowerBox (arg b 3) (arg b 4) (arg b 5) (arg b 6) a ∨
    arg b 8≤arg b 3*arg b 5*sineRight a/2+
      legFee (lowerBox (arg b 3) (arg b 4) (arg b 5) (arg b 6) a)
             (upperBox (arg b 3) (arg b 4) (arg b 5) (arg b 6) a)-slope*next a
instance (b : Box) (a : Angle):Decidable (accepts b a):=by unfold accepts;infer_instance
private def acceptsFast (b : Box) (a : Angle) : Bool :=
  if arg b 7<t a then true else
    let lo := lowerBox (arg b 3) (arg b 4) (arg b 5) (arg b 6) a
    if 4<lo then true else
      decide (arg b 8≤arg b 3*arg b 5*sineRight a/2+
        legFee lo (upperBox (arg b 3) (arg b 4) (arg b 5) (arg b 6) a)-slope*next a)

private theorem accepts_fast_iff (b : Box) (a : Angle) :
    acceptsFast b a = true ↔ accepts b a := by
  by_cases h : arg b 7<t a
  · simp [acceptsFast, accepts, h]
  · by_cases l : 4<lowerBox (arg b 3) (arg b 4) (arg b 5) (arg b 6) a <;>
      simp [acceptsFast, accepts, h, l]

open DiskCovering.N28.Lower.B17.OneEar (half high sn rise fall idx step_tax)

private theorem half_nonneg : ∀ a : Angle, 0 ≤ half a := by native_decide
private theorem high_nonneg : ∀ a : Angle, 0 ≤ high a := by native_decide
private theorem half_mono : Monotone half := by
  apply Fin.monotone_iff_le_succ.mpr
  native_decide
private theorem high_mono : Monotone high := by
  apply Fin.monotone_iff_le_succ.mpr
  native_decide
private theorem sineRight_mono : Monotone sineRight := by
  apply Fin.monotone_iff_le_succ.mpr
  native_decide
private theorem t_mono : Monotone t := by
  intro a b h
  have h' : (a.val : ℚ) ≤ b.val := by exact_mod_cast h
  unfold t
  linarith only [h']
private theorem next_mono : Monotone next := by
  intro a b h
  have h' : (a.val : ℚ) ≤ b.val := by exact_mod_cast h
  unfold next
  linarith only [h']
private theorem idx_mono : Monotone idx := by
  intro a b h
  apply Fin.le_def.mpr
  exact min_le_min le_rfl (Int.toNat_le_toNat
    (Int.floor_mono (mul_le_mul_of_nonneg_left h (by norm_num))))
private theorem rise_mono : Monotone rise :=
  Fin.monotone_iff_le_succ.mpr fun i => (step_tax i).1
private theorem fall_anti : Antitone fall :=
  Fin.antitone_iff_succ_le.mpr fun i => (step_tax i).2

private theorem lower_mono (l h k g : ℚ) (hn : 0 ≤ l) (kn : 0 ≤ k) :
    Monotone (lowerBox l h k g) := by
  intro a b hab
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_nonneg a) (half_mono hab) 2)
      (mul_nonneg (mul_nonneg (show (0 : ℚ) ≤ 4 by norm_num) hn) kn))
private theorem upper_mono (l h k g : ℚ) (hn : 0 ≤ h) (gn : 0 ≤ g) :
    Monotone (upperBox l h k g) := by
  intro a b hab
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (high_nonneg a) (high_mono hab) 2)
      (mul_nonneg (mul_nonneg (show (0 : ℚ) ≤ 4 by norm_num) hn) gn))

private def angleAt (row : Fin 128) (j : Fin 16) : Angle :=
  ⟨16*row.val+j.val, by omega⟩

private theorem angleFirst (row : Fin 128) (j : Fin 16) : angleAt row 0 ≤ angleAt row j :=
  Fin.le_def.mpr (by simp [angleAt])
private theorem angleLast (row : Fin 128) (j : Fin 16) : angleAt row j ≤ angleAt row 15 :=
  Fin.le_def.mpr (by have := j.isLt; dsimp [angleAt]; omega)

private theorem radial_nonneg :
    ∀ b : Box, 0 ≤ arg b 3 ∧ 0 ≤ arg b 4 ∧ 0 ≤ arg b 5 ∧ 0 ≤ arg b 6 := by native_decide

/-- For a full angle interval, use the lower left endpoint and upper right endpoint
of the chord, with the worst angular penalty. -/
private def angleBound (b : Box) (row : Fin 128) : Bool :=
  let a₀ := angleAt row 0
  let a₁ := angleAt row 15
  if arg b 7 < t a₀ then true else
    let lo := lowerBox (arg b 3) (arg b 4) (arg b 5) (arg b 6) a₀
    if 4 < lo then true else
      let hi := upperBox (arg b 3) (arg b 4) (arg b 5) (arg b 6) a₁
      decide (arg b 8 ≤ arg b 3*arg b 5*sineRight a₀/2 + legFee lo hi - slope*next a₁)

private theorem angleBound_sound (b : Box) (row : Fin 128) (j : Fin 16)
    (passed : angleBound b row = true) : accepts b (angleAt row j) := by
  obtain ⟨hl, hh, hk, hg⟩ := radial_nonneg b
  have lo := lower_mono (arg b 3) (arg b 4) (arg b 5) (arg b 6) hl hk (angleFirst row j)
  have hi := upper_mono (arg b 3) (arg b 4) (arg b 5) (arg b 6) hh hg (angleLast row j)
  by_cases window : arg b 7 < t (angleAt row 0)
  · exact Or.inl (window.trans_le (t_mono (angleFirst row j)))
  by_cases cutoff : 4 < lowerBox (arg b 3) (arg b 4) (arg b 5) (arg b 6) (angleAt row 0)
  · exact Or.inr (Or.inl (cutoff.trans_le lo))
  have fee := max_le_max (rise_mono (idx_mono lo)) (fall_anti (idx_mono hi))
  have sine := mul_le_mul_of_nonneg_left (sineRight_mono (angleFirst row j)) (mul_nonneg hl hk)
  have angle := mul_le_mul_of_nonneg_left (next_mono (angleLast row j)) (show 0 ≤ slope by norm_num [slope])
  simp only [angleBound, ite_eq_right window, ite_eq_right cutoff, decide_eq_true_eq] at passed
  right
  right
  unfold legFee at passed ⊢
  linarith only [passed, fee, sine, angle]

private def checkAngles (b : Box) (row : Fin 128) : Bool :=
  angleBound b row || (List.finRange 16).all fun j => acceptsFast b (angleAt row j)

private theorem check_angles_iff (b : Box) (row : Fin 128) :
    checkAngles b row = true ↔ ∀ j : Fin 16, accepts b (angleAt row j) := by
  simp only [checkAngles, Bool.or_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    accepts_fast_iff]
  exact ⟨fun h j => h.elim (angleBound_sound b row j) (· j), Or.inr⟩

private def checkBox (b : Box) : Bool :=
  (List.finRange 128).all fun row => checkAngles b row

private theorem check_box_iff (b : Box) : checkBox b = true ↔ ∀ a : Angle, accepts b a := by
  simp only [checkBox, List.all_eq_true, List.mem_finRange, true_implies, check_angles_iff]
  constructor
  · intro h a
    have angle : angleAt ⟨a.val / 16, by omega⟩ ⟨a.val % 16, by omega⟩ = a :=
      Fin.ext (by dsimp [angleAt]; omega)
    rw [← angle]
    exact h _ _
  · exact fun h _ _ => h _

/-- The original angle check over a consecutive, bounded range of boxes. -/
@[no_expose] def checkBoxRange (start count : Nat) : Bool :=
  (List.finRange count).all fun j =>
    if h : start + j.val < DiskCovering.N28.Lower.B17.Several.DoubleData.size then checkBox ⟨start + j.val, h⟩ else true

theorem checkBoxRange_sound (start count : Nat) (h : checkBoxRange start count = true)
    (j : Fin count) (bound : start + j.val < DiskCovering.N28.Lower.B17.Several.DoubleData.size) (a : Angle) :
    accepts ⟨start + j.val, bound⟩ a := by
  have hit := List.all_eq_true.mp h j (List.mem_finRange j)
  simp only [dite_eq_left bound] at hit
  exact (check_box_iff _).mp hit a

end DiskCovering.N28.Lower.B17.Several.DoubleGrid.Double
