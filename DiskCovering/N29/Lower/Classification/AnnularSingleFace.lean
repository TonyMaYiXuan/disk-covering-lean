module

public import DiskCovering.N29.Lower.Classification.OriginalScaledFaceArea
public import DiskCovering.N29.Lower.Classification.AnnularSinglePrice

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.AnnularPrice

open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
variable {D : PhysicalDiagram d mark r}

/-- Even if a face has additional owner vertices, its total owner angle
pays the single-owner price at its selected physical vertex. -/
theorem one_price (a : Orientation D.labels) (pos : ∀ f,0<tripleArea d (a.val f))
    (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    {rate ceiling : ℚ} (nonnegative : 0≤rate)
    (check : singleRun rate ceiling ⟨0,22/7⟩ 22=true)
    {f : Finset (Fin n)} (hf : f∈D.labels.1) {s : Fin n} (sm : s∈f) (so : s∈positiveOwners d) :
    area a d f-(rate:ℝ)*ownerAngle d f≤ceiling := by
  let β := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f s
  obtain ⟨domain, cap⟩ := DiskCovering.N29.Lower.Classification.OriginalArea.corner_cap (D:=D) a pos M hu hf sm
  have p0 := singleRun_sound 22 (show Exact.Interval.Contains ⟨0,22/7⟩ β from
    ⟨by simpa using domain.1,domain.2.trans (by norm_num;linarith only [Real.pi_lt_d6])⟩) check
  have non (g : Finset (Fin n)) (v : Fin n) : 0≤DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g v := by
    unfold DiskCovering.N29.Lower.Classification.OriginalAngles.corner; split
    · exact (angle_mem_Icc _ _).1
    · rfl
  have own : β≤ownerAngle d f := Finset.single_le_sum (f:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f)
    (fun i _ => non f i) (Finset.mem_inter.mpr ⟨sm,so⟩)
  have fee := mul_le_mul_of_nonneg_left own (show (0:ℝ)≤rate by exact_mod_cast nonnegative)
  linarith only [cap,fee,p0]
end
end DiskCovering.N29.Lower.Classification.AnnularPrice
