module

public import DiskCovering.Geometry.Radial.BoundaryPhase
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! A literal finite turn table is extended to all integer indices.
This is the bridge needed by guarded DBM windows: wrap offsets are proved
from integer division, not inferred from the number of crossed vertices. -/
namespace DiskCovering.N23.Lower.Classification.CyclicLift

open Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

structure Chart (b : ℕ) (cap : ℝ) where
  positive : 0 < b
  turn : Fin (b + 1) → ℝ
  initial : turn 0 = 0
  final : turn (Fin.last b) = 1
  adjacent : ∀ i : Fin b,
    0 ≤ turn i.succ - turn i.castSucc ∧ turn i.succ - turn i.castSucc ≤ cap

namespace Chart

variable {b : ℕ} {cap : ℝ} (C : Chart b cap)

def index (i : ℤ) : Fin b :=
  ⟨(i % (b : ℤ)).toNat, by
    have hb : (0 : ℤ) < b := by exact_mod_cast C.positive
    have hlo := Int.emod_nonneg i hb.ne'
    have hhi := Int.emod_lt_of_pos i hb
    omega⟩

theorem index_val (i : ℤ) : ((C.index i).val : ℤ) = i % (b : ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg i
    (show (b : ℤ) ≠ 0 from by exact_mod_cast C.positive.ne'))

def lift (i : ℤ) : ℝ :=
  C.turn (C.index i).castSucc + ((i / (b : ℤ) : ℤ) : ℝ)

theorem index_add_period (i : ℤ) : C.index (i + (b : ℤ)) = C.index i := by
  apply Fin.ext
  simp only [index, Int.add_emod_right]

theorem period (i : ℤ) : C.lift (i + (b : ℤ)) = C.lift i + 1 := by
  have hb : (b : ℤ) ≠ 0 := by exact_mod_cast C.positive.ne'
  have hd : (i + (b : ℤ)) / (b : ℤ) = i / (b : ℤ) + 1 := by
    simpa only [one_mul] using Int.add_mul_ediv_right i 1 hb
  simp only [lift, C.index_add_period, hd, Int.cast_add, Int.cast_one]
  ring

theorem index_fin (i : Fin b) : C.index (i.val : ℤ) = i := by
  apply Fin.ext
  have hi : (i.val : ℤ) < b := by exact_mod_cast i.isLt
  simp only [index, Int.emod_eq_of_lt (Int.natCast_nonneg _) hi, Int.toNat_natCast]

theorem lift_fin (i : Fin b) : C.lift (i.val : ℤ) = C.turn i.castSucc := by
  have hi : (i.val : ℤ) < b := by exact_mod_cast i.isLt
  simp only [lift, C.index_fin,
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hi, Int.cast_zero, add_zero]

theorem lift_zero : C.lift 0 = 0 := by
  have h := C.lift_fin ⟨0, C.positive⟩
  change C.lift 0 = C.turn 0 at h
  rw [h, C.initial]

private theorem next_div_mod (C : Chart b cap) (i : ℤ) :
    ((i % (b : ℤ)) + 1 < (b : ℤ) ∧
      (i + 1) / (b : ℤ) = i / (b : ℤ) ∧
      (i + 1) % (b : ℤ) = i % (b : ℤ) + 1) ∨
    (i % (b : ℤ) + 1 = (b : ℤ) ∧
      (i + 1) / (b : ℤ) = i / (b : ℤ) + 1 ∧
      (i + 1) % (b : ℤ) = 0) := by
  have hb : (0 : ℤ) < b := by exact_mod_cast C.positive
  have hlo := Int.emod_nonneg i hb.ne'
  have hhi := Int.emod_lt_of_pos i hb
  have he := Int.emod_add_mul_ediv i (b : ℤ)
  by_cases h : i % (b : ℤ) + 1 < (b : ℤ)
  · refine Or.inl ⟨h, ?_⟩
    apply (Int.ediv_emod_unique hb).mpr
    exact ⟨by linarith, by omega, h⟩
  · have hlast : i % (b : ℤ) + 1 = (b : ℤ) := by omega
    refine Or.inr ⟨hlast, ?_⟩
    apply (Int.ediv_emod_unique hb).mpr
    exact ⟨by nlinarith, by norm_num, hb⟩

/-- The infinite lift has exactly the same individual gaps as the finite
table, including the gap through the first/last cut. -/
theorem gap_eq (i : ℤ) :
    C.lift (i + 1) - C.lift i =
      C.turn (C.index i).succ - C.turn (C.index i).castSucc := by
  rcases C.next_div_mod i with ⟨hsmall, hdiv, hmod⟩ | ⟨hlast, hdiv, hmod⟩
  · have hindex : (C.index (i + 1)).castSucc = (C.index i).succ := by
      apply Fin.ext
      have ha := C.index_val (i + 1)
      have hb := C.index_val i
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    simp only [lift, hindex, hdiv]
    ring
  · have hz : (C.index (i + 1)).castSucc = 0 := by
      apply Fin.ext
      have ha := C.index_val (i + 1)
      simp only [Fin.val_castSucc, Fin.val_zero]
      omega
    have he : (C.index i).succ = Fin.last b := by
      apply Fin.ext
      have hb := C.index_val i
      simp only [Fin.val_succ, Fin.val_last]
      omega
    simp only [lift, hz, he, C.initial, C.final, hdiv,
      Int.cast_add, Int.cast_one]
    ring

theorem gaps (i : ℤ) :
    0 ≤ C.lift (i + 1) - C.lift i ∧ C.lift (i + 1) - C.lift i ≤ cap := by
  rw [C.gap_eq]
  exact C.adjacent _

theorem monotone_turn : Monotone C.turn := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  exact sub_nonneg.mp (C.adjacent i).1

theorem turn_range (i : Fin (b + 1)) : 0 ≤ C.turn i ∧ C.turn i ≤ 1 := by
  constructor
  · rw [← C.initial]
    exact C.monotone_turn (Fin.zero_le i)
  · rw [← C.final]
    exact C.monotone_turn (Fin.le_last i)

theorem first_period_range (i : Fin b) : 0 ≤ C.lift (i.val : ℤ) ∧ C.lift (i.val : ℤ) ≤ 1 := by
  rw [C.lift_fin]
  exact C.turn_range i.castSucc

def point (i : Fin b) : Point := boundaryPoint (C.turn i.castSucc)

def cast {b' : ℕ} (h : b = b') : Chart b' cap := h ▸ C

theorem cast_point {b' : ℕ} (h : b = b') (i : Fin b') :
    (C.cast h).point i = C.point (Fin.cast h.symm i) := by
  subst b'
  rfl

theorem boundaryPoint_add_int (x : ℝ) (k : ℤ) :
    boundaryPoint (x + (k : ℝ)) = boundaryPoint x := by
  apply Prod.ext
  · change Real.cos (2 * Real.pi * (x + (k : ℝ))) = Real.cos (2 * Real.pi * x)
    rw [mul_add, mul_comm (2 * Real.pi) (k : ℝ), Real.cos_add_int_mul_two_pi]
  · change Real.sin (2 * Real.pi * (x + (k : ℝ))) = Real.sin (2 * Real.pi * x)
    rw [mul_add, mul_comm (2 * Real.pi) (k : ℝ), Real.sin_add_int_mul_two_pi]

theorem anchors (i : ℤ) : C.point (C.index i) = boundaryPoint (C.lift i) := by
  rw [lift, boundaryPoint_add_int]
  rfl

theorem finite_sum :
    (∑ i : Fin b, (C.turn i.succ - C.turn i.castSucc)) = 1 := by
  let t : ℕ → ℝ := fun k => if h : k < b + 1 then C.turn ⟨k, h⟩ else 0
  have hgap (i : Fin b) :
      C.turn i.succ - C.turn i.castSucc = Geometry.Radial.BoundaryPhase.gap b t i := by
    simp only [Geometry.Radial.BoundaryPhase.gap, t, dite_eq_left (show i.val + 1 < b + 1 by omega),
      dite_eq_left (show i.val < b + 1 by omega)]
    rfl
  have hp : t b = t 0 + 1 := by
    simp only [t, dite_eq_left (show b < b + 1 by omega),
      dite_eq_left (show 0 < b + 1 by omega)]
    change C.turn (Fin.last b) = C.turn 0 + 1
    rw [C.initial, C.final]
    norm_num
  calc
    _ = ∑ i : Fin b, Geometry.Radial.BoundaryPhase.gap b t i :=
      Finset.sum_congr rfl (fun i _ => hgap i)
    _ = 1 := Geometry.Radial.BoundaryPhase.sum_gap_of_period hp

end Chart
end
end DiskCovering.N23.Lower.Classification.CyclicLift
