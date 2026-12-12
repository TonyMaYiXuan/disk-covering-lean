module

public import DiskCovering.N29.Lower.B16.ShiftPay

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
open DiskCovering.N29.Lower.Classification (cycleNext)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

theorem ordered_wind {u : O→Point} {a : O→ℝ} (A : K9.Classification.SixteenNinePlain.Ordered u a) :
    DiskCovering.N29.Lower.B16.Classification.SixteenWind.form u≤0 := by
  let g := fun i => a i/(2*Real.pi)
  have pos : 0<2*Real.pi := by positivity
  have next : ∀ i : O,cycleNext i=i+1 := by decide
  have turn (i) : 2*Real.pi*g i=a i := by dsimp [g];field_simp
  apply DiskCovering.N29.Lower.B16.Classification.SixteenWind.zero_budget_closed rfl u g A.unit_length
  · intro i
    rw [next,A.transport]
    simp only [rotatePoint,turn,Residual.Receiver00.rotate]
  · simp only [g,←Finset.sum_div,A.degree_one,div_self pos.ne']
  · intro i
    exact (div_le_iff₀ pos).mpr (by simpa only [mul_comm] using A.capped i)

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
