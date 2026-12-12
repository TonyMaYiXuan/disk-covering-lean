module

public import DiskCovering.N19.Lower.Energy.Scalar.FGConcavity
public import DiskCovering.N19.Lower.Energy.Scalar.B14Lower

@[expose] public section

/-! Actual, whole-family B14 exclusion using the common 0<r≤2/7
concavity theorem instantiated at the unique N19 radius. -/

namespace DiskCovering.N19.Lower.Energy.Scalar.B14Actual

open Classification.Model
noncomputable section

theorem F_line {a : ℝ} (ha : a ∈ Set.Icc 0 A) :
    F a ≤ 2291 / 10000 - (2 / 3) * a :=
  DiskCovering.N19.Lower.Energy.Scalar.B14Analytic.F_line Model.FGConcavity.F_concave ha

theorem J_line {a : ℝ} (ha : a ∈ DiskCovering.N19.Lower.Energy.Scalar.B14Analytic.Jdomain) :
    DiskCovering.N19.Lower.Energy.Scalar.B14Anchors.J a ≤ 1099 / 5000 - (2 / 3) * a :=
  DiskCovering.N19.Lower.Energy.Scalar.B14Analytic.J_line Model.FGConcavity.F_concave ha

theorem exclude {ρ : ℝ} (raw : RawCircle ρ)
    (hB : raw.B = 14) (hI : raw.I = 5) (hk : raw.k = 5)
    (hK : raw.supportCount = 5) : False :=
  DiskCovering.N19.Lower.Energy.Scalar.B14Lower.exclude Model.FGConcavity.F_concave raw hB hI hk hK

theorem not_b14 {ρ : ℝ} (raw : RawCircle ρ) :
    ¬ (raw.B = 14 ∧ raw.I = 5 ∧ raw.k = 5 ∧ raw.supportCount = 5) := by
  rintro ⟨hB, hI, hk, hK⟩
  exact exclude raw hB hI hk hK

end
end DiskCovering.N19.Lower.Energy.Scalar.B14Actual
