module

public import DiskCovering.Geometry.UnitDiskVoronoi.Boundary

@[expose] public section

/-! Integer-shift invariance of the existing unit-circle turn parameter.
This small provider is independent of boundary-neighbor graph extraction. -/
namespace DiskCovering.Geometry.Radial.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi (boundaryPoint boundaryPoint_period_one)
noncomputable section

theorem boundaryPoint_nat_shift (u : ℝ) (n : ℕ) :
    boundaryPoint (u + (n : ℝ)) = boundaryPoint u := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, boundaryPoint_period_one, ih]

theorem boundaryPoint_int_shift (u : ℝ) (n : ℤ) :
    boundaryPoint (u + (n : ℝ)) = boundaryPoint u := by
  cases n with
  | ofNat n => exact boundaryPoint_nat_shift u n
  | negSucc n =>
      have h := boundaryPoint_nat_shift (u - ((n + 1 : ℕ) : ℝ)) (n + 1)
      have he : u - ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) = u := by ring
      rw [he] at h
      have hneg : u + ((Int.negSucc n : ℤ) : ℝ) = u - ((n+1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hneg]
      exact h.symm

end
end DiskCovering.Geometry.Radial.UnitDiskVoronoi
