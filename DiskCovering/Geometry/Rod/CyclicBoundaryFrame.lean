module

public import DiskCovering.Geometry.Radial.BoundaryPhase
public import DiskCovering.Geometry.Basic.UnitReflection

@[expose] public section

namespace DiskCovering.Geometry.Rod.BoundaryPhase
open Radial.BoundaryPhase (length_vsub_eq_of_sqDist_eq rotate_to_origin sqDist_rotatePoint)
open DiskCovering.Geometry.Basic (length sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi

noncomputable section

structure CyclicMap (b : Nat) where
  shift : Fin b
  reversed : Bool
  deriving DecidableEq, Repr

def CyclicMap.index {b : Nat} (m : CyclicMap b) (j : Nat) : Nat :=
  if m.reversed then (m.shift.val+b-j)%b else (m.shift.val+j)%b

def CyclicMap.gapIndex {b : Nat} (m : CyclicMap b) (i : Fin b) : Nat :=
  if m.reversed then (m.shift.val+2*b-1-i.val)%b else (m.shift.val+i.val)%b

def CyclicMap.turn {b : Nat} (m : CyclicMap b) (t : Nat → ℝ) (j : Nat) : ℝ :=
  if m.reversed then
    t m.shift.val-t (m.index j)+if m.shift.val<j then 1 else 0
  else t (m.index j)-t m.shift.val+if b≤m.shift.val+j then 1 else 0

def CyclicMap.frame {b : Nat} (m : CyclicMap b) (t : Nat → ℝ) (p : Point) : Point :=
  if m.reversed then Basic.UnitReflection.apply (boundaryPoint (t m.shift.val)) p
  else rotatePoint (-t m.shift.val) p

theorem CyclicMap.index_lt {b : Nat} (m : CyclicMap b) (j : Nat) : m.index j<b := by
  have hb : 0<b := by have := m.shift.isLt; omega
  unfold index
  split_ifs <;> exact Nat.mod_lt _ hb

theorem CyclicMap.gapIndex_lt {b : Nat} (m : CyclicMap b) (i : Fin b) : m.gapIndex i<b := by
  have hb : 0<b := by have := m.shift.isLt; omega
  unfold gapIndex
  split_ifs <;> exact Nat.mod_lt _ hb

theorem CyclicMap.turn_zero {b : Nat} (m : CyclicMap b) (t : Nat → ℝ) : m.turn t 0=0 := by
  have hs := m.shift.isLt
  cases h : m.reversed <;>
    simp [turn,index,h,Nat.mod_eq_of_lt hs,Nat.add_mod_right,show ¬ b≤m.shift.val by omega]

theorem CyclicMap.turn_period {b : Nat} (m : CyclicMap b) (t : Nat → ℝ) :
    m.turn t b=m.turn t 0+1 := by
  rw [m.turn_zero]
  have hs := m.shift.isLt
  cases h : m.reversed <;>
    simp [turn,index,h,Nat.mod_eq_of_lt hs,Nat.add_mod_right,hs]

/-- Reindexing a lifted circle transports consecutive gaps, including the cut.
The period is used only when the two successive positions cross that cut. -/
theorem CyclicMap.turn_step {b : ℕ} (m : CyclicMap b) (t : ℕ → ℝ)
    (hp : t b = t 0 + 1) (i : Fin b) :
    m.turn t (i.val + 1) - m.turn t i.val =
      t (m.gapIndex i + 1) - t (m.gapIndex i) := by
  rcases m with ⟨s, reversed⟩
  have hs := s.isLt
  have hi := i.isLt
  cases reversed
  · simp only [turn, index, gapIndex, Bool.false_eq_true, ite_false]
    by_cases h : s.val + i.val + 1 < b
    · simp only [← Nat.add_assoc]
      rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show s.val + i.val < b by omega),
        ite_eq_right (show ¬ b ≤ s.val + i.val + 1 by omega),
        ite_eq_right (show ¬ b ≤ s.val + i.val by omega)]
      ring
    · by_cases he : s.val + i.val + 1 = b
      · simp only [← Nat.add_assoc]
        rw [Nat.mod_eq_of_lt (show s.val + i.val < b by omega), he, Nat.mod_self, hp,
          ite_eq_right (show ¬ b ≤ s.val + i.val by omega)]
        simp only [le_refl, ite_true]
        ring
      · have hcur : b ≤ s.val + i.val := by omega
        have hnext : b ≤ s.val + (i.val + 1) := by omega
        have ecur : (s.val + i.val) % b = s.val + i.val - b :=
          (Nat.mod_eq_sub_mod hcur).trans (Nat.mod_eq_of_lt (by omega))
        have enext : (s.val + (i.val + 1)) % b = s.val + i.val - b + 1 := by
          rw [Nat.mod_eq_sub_mod hnext, Nat.mod_eq_of_lt (show s.val + (i.val + 1) - b < b by omega)]
          omega
        rw [ecur, enext, ite_eq_left hcur, ite_eq_left hnext]
        ring
  · simp only [turn, index, gapIndex, ite_true]
    have hgap : (s.val + 2 * b - 1 - i.val) % b = (s.val + b - (i.val + 1)) % b := by
      rw [show s.val + 2 * b - 1 - i.val = b + (s.val + b - (i.val + 1)) by omega,
        Nat.add_mod_left]
    rw [hgap]
    by_cases h : i.val < s.val
    · have ecur : (s.val + b - i.val) % b = s.val - i.val := by
        rw [show s.val + b - i.val = b + (s.val - i.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have enext : (s.val + b - (i.val + 1)) % b = s.val - (i.val + 1) := by
        rw [show s.val + b - (i.val + 1) = b + (s.val - (i.val + 1)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [ecur, enext, ite_eq_right (show ¬ s.val < i.val by omega),
        ite_eq_right (show ¬ s.val < i.val + 1 by omega),
        show s.val - (i.val + 1) + 1 = s.val - i.val by omega]
      ring
    · by_cases he : i.val = s.val
      · rw [show s.val + b - i.val = b by omega, Nat.mod_self,
          Nat.mod_eq_of_lt (show s.val + b - (i.val + 1) < b by omega),
          show s.val + b - (i.val + 1) + 1 = b by omega, hp,
          ite_eq_right (show ¬ s.val < i.val by omega), ite_eq_left (show s.val < i.val + 1 by omega)]
        ring
      · rw [Nat.mod_eq_of_lt (show s.val + b - i.val < b by omega),
          Nat.mod_eq_of_lt (show s.val + b - (i.val + 1) < b by omega),
          ite_eq_left (show s.val < i.val by omega), ite_eq_left (show s.val < i.val + 1 by omega),
          show s.val + b - (i.val + 1) + 1 = s.val + b - i.val by omega]
        ring

theorem CyclicMap.frame_point {b : Nat} (m : CyclicMap b) (t : Nat → ℝ) (i : Nat) :
    m.frame t (boundaryPoint (t (m.index i)))=boundaryPoint (m.turn t i) := by
  cases hr : m.reversed
  · simp only [frame,hr,Bool.false_eq_true,ite_false]
    rw [Radial.BoundaryPhase.rotate_to_origin]
    simp only [turn,hr,Bool.false_eq_true,ite_false]
    split_ifs <;> simp only [boundaryPoint_period_one,add_zero]
  · simp only [frame,hr,ite_true]
    change Basic.UnitReflection.apply (Circle.CirclePhaseBall.point (t m.shift.val))
      (Circle.CirclePhaseBall.point (t (m.index i)))=boundaryPoint _
    rw [Basic.UnitReflection.phase_formula]
    change boundaryPoint (t m.shift.val-t (m.index i))=boundaryPoint _
    simp only [turn,hr,ite_true]
    split_ifs <;> simp only [boundaryPoint_period_one,add_zero]

theorem CyclicMap.frame_norm {b : Nat} (m : CyclicMap b) (t : Nat → ℝ) (p : Point) :
    sqNorm (m.frame t p)=sqNorm p := by
  cases hr : m.reversed
  · simp only [frame,hr,Bool.false_eq_true,ite_false,sqNorm_rotatePoint]
  · simpa only [frame,hr,ite_true] using Basic.UnitReflection.sqNorm_apply
      (boundaryPoint (t m.shift.val)) p (boundaryPoint_sqNorm _)

theorem CyclicMap.frame_sqDist {b : Nat} (m : CyclicMap b) (t : Nat → ℝ) (p q : Point) :
    sqDist (m.frame t p) (m.frame t q)=sqDist p q := by
  cases hr : m.reversed
  · simp only [frame,hr,Bool.false_eq_true,ite_false,Radial.BoundaryPhase.sqDist_rotatePoint]
  · simpa only [frame,hr,ite_true] using Basic.UnitReflection.sqDist_apply
      (boundaryPoint (t m.shift.val)) p q (boundaryPoint_sqNorm _)

theorem CyclicMap.frame_length {b : Nat} (m : CyclicMap b) (t : Nat → ℝ) (p q : Point) :
    length (vsub (m.frame t p) (m.frame t q))=length (vsub p q) :=
  Radial.BoundaryPhase.length_vsub_eq_of_sqDist_eq (m.frame_sqDist t p q)

end
end DiskCovering.Geometry.Rod.BoundaryPhase
