module

public import DiskCovering.N29.Lower.Classification.AnnularClusterRun
public import DiskCovering.N29.Lower.Classification.AnnularPriceRun
meta import DiskCovering.N29.Lower.Classification.AnnularClusterRun
meta import DiskCovering.N29.Lower.Classification.AnnularPriceRun

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.AnnularPrice
open DiskCovering.N29.Lower.Classification.AnnularPrice (Price leaf run singleRun)
/- verify_owner_angle_balance.run B=16, L=11. b6614726f8a1d192ea15a6157b6655462f20c638a2c42a8d35f82edfc0254c6c -/
def small16 : Price := ⟨(11/20),(35/4),(-277/125)⟩
def ceiling16 : ℚ := (39/50)
theorem small16_rim_cell : leaf small16 ⟨399/100,401/100⟩ ⟨399/100,401/100⟩ ⟨195/1000,205/1000⟩=true := by native_decide
theorem small16_single : singleRun small16.rate ceiling16 ⟨0,22/7⟩ 22=true := by native_decide
def ten16 : Price := ⟨(29/50),(17/2),(-266/125)⟩
def tenUnit : ℚ := (367/500)
theorem ten16_rim_cell : leaf ten16 ⟨399/100,401/100⟩ ⟨399/100,401/100⟩ ⟨195/1000,205/1000⟩=true := by native_decide
theorem ten16_one : DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster.run false ten16.rate tenUnit ⟨0,11/7⟩ 24=true := by native_decide
theorem ten16_two : DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster.run true ten16.rate tenUnit ⟨0,11/7⟩ 24=true := by native_decide
end DiskCovering.N29.Lower.B16.Classification.AnnularPrice
