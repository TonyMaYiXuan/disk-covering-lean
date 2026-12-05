module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block001

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.Affines

theorem a753 (z : Root.Vector) : v753 z = 0 := by
  simp only [v753, a752, a212]
  ring

theorem a754 (z : Root.Vector) : v754 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 9 := by
  simp only [v754, a16, a737]
  ring

theorem a755 (z : Root.Vector) : v755 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 9 := by
  simp only [v755, a754, a744]
  ring

theorem a756 (z : Root.Vector) : v756 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 9 := by
  simp only [v756, a755, a212]
  ring

theorem a757 (z : Root.Vector) : v757 z = 6 := by
  simp only [v757]
  norm_num

theorem a758 (z : Root.Vector) : v758 z = (-6 : ℝ) * chartMap z 1 + (6 : ℝ) * chartMap z 10 := by
  simp only [v758, a757, a741]
  ring

theorem a759 (z : Root.Vector) : v759 z = (-6 : ℝ) * chartMap z 1 + (6 : ℝ) * chartMap z 10 := by
  simp only [v759, a747, a758]
  ring

theorem a760 (z : Root.Vector) : v760 z = (-6 : ℝ) * chartMap z 1 + (6 : ℝ) * chartMap z 10 := by
  simp only [v760, a759, a212]
  ring

theorem a761 (z : Root.Vector) : v761 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v761, a112]
  ring

theorem a762 (z : Root.Vector) : v762 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v762, a752, a761]
  ring

theorem a763 (z : Root.Vector) : v763 z = (-1 : ℝ) * chartMap z 6 := by
  simp only [v763, a735, a85]

theorem a764 (z : Root.Vector) : v764 z = (-1 : ℝ) * chartMap z 6 + chartMap z 9 := by
  simp only [v764, a734, a763]
  ring

theorem a765 (z : Root.Vector) : v765 z = (-1 : ℝ) * chartMap z 7 := by
  simp only [v765, a735, a86]

theorem a766 (z : Root.Vector) : v766 z = (-1 : ℝ) * chartMap z 7 + chartMap z 10 := by
  simp only [v766, a739, a765]
  ring

theorem a767 (z : Root.Vector) : v767 z = 0 := by
  simp only [v767, a133, a764]
  ring

theorem a768 (z : Root.Vector) : v768 z = 0 := by
  simp only [v768, a133, a766]
  ring

theorem a769 (z : Root.Vector) : v769 z = 0 := by
  simp only [v769, a767, a768]
  ring

theorem a770 (z : Root.Vector) : v770 z = 0 := by
  simp only [v770, a769, a212]
  ring

theorem a771 (z : Root.Vector) : v771 z = (2 : ℝ) * chartMap z 6 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v771, a742, a764]
  ring

theorem a772 (z : Root.Vector) : v772 z = (2 : ℝ) * chartMap z 6 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v772, a771, a768]
  ring

theorem a773 (z : Root.Vector) : v773 z = (2 : ℝ) * chartMap z 6 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v773, a772, a212]
  ring

theorem a774 (z : Root.Vector) : v774 z = (6 : ℝ) * chartMap z 7 + (-6 : ℝ) * chartMap z 10 := by
  simp only [v774, a748, a766]
  ring

theorem a775 (z : Root.Vector) : v775 z = (6 : ℝ) * chartMap z 7 + (-6 : ℝ) * chartMap z 10 := by
  simp only [v775, a767, a774]
  ring

theorem a776 (z : Root.Vector) : v776 z = (6 : ℝ) * chartMap z 7 + (-6 : ℝ) * chartMap z 10 := by
  simp only [v776, a775, a212]
  ring

end DiskCovering.N27.Upper.StressChart.Circuit.Affines
