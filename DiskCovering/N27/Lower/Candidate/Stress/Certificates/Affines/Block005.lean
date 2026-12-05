module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block004

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.Affines

theorem a825 (z : Root.Vector) : v825 z = (-1 : ℝ) * chartMap z 6 + chartMap z 11 := by
  simp only [v825, a803, a763]
  ring

theorem a826 (z : Root.Vector) : v826 z = (-1 : ℝ) * chartMap z 7 + chartMap z 12 := by
  simp only [v826, a806, a765]
  ring

theorem a827 (z : Root.Vector) : v827 z = 0 := by
  simp only [v827, a133, a825]
  ring

theorem a828 (z : Root.Vector) : v828 z = 0 := by
  simp only [v828, a133, a826]
  ring

theorem a829 (z : Root.Vector) : v829 z = 0 := by
  simp only [v829, a827, a828]
  ring

theorem a830 (z : Root.Vector) : v830 z = 0 := by
  simp only [v830, a829, a212]
  ring

theorem a831 (z : Root.Vector) : v831 z = (2 : ℝ) * chartMap z 6 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v831, a742, a825]
  ring

theorem a832 (z : Root.Vector) : v832 z = (2 : ℝ) * chartMap z 6 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v832, a831, a828]
  ring

theorem a833 (z : Root.Vector) : v833 z = (2 : ℝ) * chartMap z 6 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v833, a832, a212]
  ring

theorem a834 (z : Root.Vector) : v834 z = (6 : ℝ) * chartMap z 7 + (-6 : ℝ) * chartMap z 12 := by
  simp only [v834, a748, a826]
  ring

theorem a835 (z : Root.Vector) : v835 z = (6 : ℝ) * chartMap z 7 + (-6 : ℝ) * chartMap z 12 := by
  simp only [v835, a827, a834]
  ring

theorem a836 (z : Root.Vector) : v836 z = (6 : ℝ) * chartMap z 7 + (-6 : ℝ) * chartMap z 12 := by
  simp only [v836, a835, a212]
  ring

theorem a837 (z : Root.Vector) : v837 z = (-2 : ℝ) * chartMap z 6 + (2 : ℝ) * chartMap z 11 := by
  simp only [v837, a16, a825]
  ring

theorem a838 (z : Root.Vector) : v838 z = (-2 : ℝ) * chartMap z 6 + (2 : ℝ) * chartMap z 11 := by
  simp only [v838, a837, a828]
  ring

theorem a839 (z : Root.Vector) : v839 z = (-2 : ℝ) * chartMap z 6 + (2 : ℝ) * chartMap z 11 := by
  simp only [v839, a838, a212]
  ring

theorem a840 (z : Root.Vector) : v840 z = (-6 : ℝ) * chartMap z 7 + (6 : ℝ) * chartMap z 12 := by
  simp only [v840, a757, a826]
  ring

theorem a841 (z : Root.Vector) : v841 z = (-6 : ℝ) * chartMap z 7 + (6 : ℝ) * chartMap z 12 := by
  simp only [v841, a827, a840]
  ring

theorem a842 (z : Root.Vector) : v842 z = (-6 : ℝ) * chartMap z 7 + (6 : ℝ) * chartMap z 12 := by
  simp only [v842, a841, a212]
  ring

theorem a843 (z : Root.Vector) : v843 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v843, a829, a761]
  ring

theorem a844 (z : Root.Vector) : v844 z = (-1 : ℝ) * chartMap z 8 := by
  simp only [v844, a735, a87]

theorem a845 (z : Root.Vector) : v845 z = (-1 : ℝ) * chartMap z 8 + chartMap z 11 := by
  simp only [v845, a803, a844]
  ring

theorem a846 (z : Root.Vector) : v846 z = 0 := by
  simp only [v846, a133, a845]
  ring

theorem a847 (z : Root.Vector) : v847 z = 0 := by
  simp only [v847, a133, a806]
  ring

theorem a848 (z : Root.Vector) : v848 z = 0 := by
  simp only [v848, a846, a847]
  ring

end DiskCovering.N27.Upper.StressChart.Circuit.Affines
