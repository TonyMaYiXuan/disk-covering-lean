module

public import DiskCovering.N19.Lower.Classification.HexagonPolar

@[expose] public section

/-! Capacity resources survive exactly the same planar isometry and
radius normalization used for the actual half-hexagon vertices. -/

namespace DiskCovering.N19.Lower.Residual.Hexagon.WitnessTransport
open DiskCovering.Geometry.Basic (length_sq sqNorm)

open Classification.Model Classification.HexagonFaces Classification.HexagonPolar
noncomputable section

theorem sqNorm_eq {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) :
    sqNorm (witness raw hk start reverse j) =
      sqNorm (DiskCovering.N19.Lower.Residual.Hexagon.RawCapacity.normalizedWitness raw (edgeIndex raw hk start reverse j)) := by
  rw [← length_sq, ← length_sq, witness, point_length, DiskCovering.N19.Lower.Residual.Hexagon.RawCapacity.normalizedWitness_length]
  rfl

theorem capacity {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) :
    DiskCovering.N19.Lower.Residual.Hexagon.CapacityProfile.lowerZ ≤ sqNorm (witness raw hk start reverse j) ∧
      raw.arc (raw.supportOwner (edgeIndex raw hk start reverse j)) ≤
        DiskCovering.N19.Lower.Residual.Hexagon.CapacityProfile.capacity (sqNorm (witness raw hk start reverse j)) := by
  rw [sqNorm_eq]
  exact DiskCovering.N19.Lower.Residual.Hexagon.RawCapacity.witness_capacity raw _

theorem line {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) (i : Fin 45) :
    raw.arc (raw.supportOwner (edgeIndex raw hk start reverse j)) ≤
      ((DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.line i).slope : ℝ) * sqNorm (witness raw hk start reverse j) +
        ((DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.line i).intercept : ℝ) := by
  rw [sqNorm_eq]
  exact DiskCovering.N19.Lower.Residual.Hexagon.RawCapacity.witness_line raw _ i

theorem sqNorm_bounds {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) :
    (64 / 25 : ℝ) ≤ sqNorm (witness raw hk start reverse j) ∧
      sqNorm (witness raw hk start reverse j) < 13 := by
  have h := (capacity raw hk start reverse j).1
  have hs13 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  have hr : (18 / 5 : ℝ) < Real.sqrt 13 := by
    nlinarith [Real.sqrt_nonneg (13 : ℝ)]
  have hl : (64 / 25 : ℝ) < DiskCovering.N19.Lower.Residual.Hexagon.CapacityProfile.lowerZ := by
    unfold DiskCovering.N19.Lower.Residual.Hexagon.CapacityProfile.lowerZ
    nlinarith
  refine ⟨hl.le.trans h, ?_⟩
  rw [sqNorm_eq]
  exact DiskCovering.N19.Lower.Residual.Hexagon.RawCapacity.normalizedWitness_sq_lt_thirteen raw _

end
end DiskCovering.N19.Lower.Residual.Hexagon.WitnessTransport
