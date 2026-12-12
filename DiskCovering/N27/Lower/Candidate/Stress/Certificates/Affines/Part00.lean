module

public import DiskCovering.N27.Lower.Candidate.Stress.StressDerivatives

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit (coordinate_0 coordinate_1 coordinate_10 coordinate_11 coordinate_12 coordinate_13 coordinate_16 coordinate_17 coordinate_18 coordinate_19 coordinate_2 coordinate_20 coordinate_3 coordinate_4 coordinate_5 coordinate_6 coordinate_7 coordinate_8 coordinate_9)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v10 v100 v103 v112 v12 v121 v123 v125 v127 v128 v16 v4 v61 v62 v71 v73 v77 v82 v83 v84 v85 v86 v87)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a4 (z : Root.Vector) : v4 z = chartMap z 20 := by
  exact coordinate_20 z

theorem a10 (z : Root.Vector) : v10 z = 1 := by
  simp only [v10]
  norm_num

theorem a12 (z : Root.Vector) : v12 z = 3 := by
  simp only [v12]
  norm_num

theorem a16 (z : Root.Vector) : v16 z = 2 := by
  simp only [v16]
  norm_num

theorem a61 (z : Root.Vector) : v61 z = chartMap z 0 := by
  exact coordinate_0 z

theorem a62 (z : Root.Vector) : v62 z = chartMap z 1 := by
  exact coordinate_1 z

theorem a71 (z : Root.Vector) : v71 z = chartMap z 16 := by
  exact coordinate_16 z

theorem a73 (z : Root.Vector) : v73 z = chartMap z 17 := by
  exact coordinate_17 z

theorem a77 (z : Root.Vector) : v77 z = chartMap z 2 := by
  exact coordinate_2 z

theorem a82 (z : Root.Vector) : v82 z = chartMap z 3 := by
  exact coordinate_3 z

theorem a83 (z : Root.Vector) : v83 z = chartMap z 4 := by
  exact coordinate_4 z

theorem a84 (z : Root.Vector) : v84 z = chartMap z 5 := by
  exact coordinate_5 z

theorem a85 (z : Root.Vector) : v85 z = chartMap z 6 := by
  exact coordinate_6 z

theorem a86 (z : Root.Vector) : v86 z = chartMap z 7 := by
  exact coordinate_7 z

theorem a87 (z : Root.Vector) : v87 z = chartMap z 8 := by
  exact coordinate_8 z

theorem a100 (z : Root.Vector) : v100 z = chartMap z 18 := by
  exact coordinate_18 z

theorem a103 (z : Root.Vector) : v103 z = chartMap z 19 := by
  exact coordinate_19 z

theorem a112 (z : Root.Vector) : v112 z = (2 : ℝ) * chartMap z 20 := by
  simp only [v112, a16, a4]

theorem a121 (z : Root.Vector) : v121 z = chartMap z 11 := by
  exact coordinate_11 z

theorem a123 (z : Root.Vector) : v123 z = chartMap z 9 := by
  exact coordinate_9 z

theorem a125 (z : Root.Vector) : v125 z = chartMap z 12 := by
  exact coordinate_12 z

theorem a127 (z : Root.Vector) : v127 z = chartMap z 10 := by
  exact coordinate_10 z

theorem a128 (z : Root.Vector) : v128 z = chartMap z 13 := by
  exact coordinate_13 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit (coordinate_14 coordinate_15)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v130 v132 v133 v212 v733 v734 v735 v736 v737 v738 v739 v740 v741 v742 v743 v744 v745 v746 v747 v748 v749 v750 v751 v752)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a130 (z : Root.Vector) : v130 z = chartMap z 14 := by
  exact coordinate_14 z

theorem a132 (z : Root.Vector) : v132 z = chartMap z 15 := by
  exact coordinate_15 z

theorem a133 (z : Root.Vector) : v133 z = 0 := by
  simp only [v133]
  norm_num

theorem a212 (z : Root.Vector) : v212 z = 0 := by
  simp only [v212, a133]
  ring

theorem a733 (z : Root.Vector) : v733 z = chartMap z 9 := by
  simp only [v733, a10, a123]
  ring

theorem a734 (z : Root.Vector) : v734 z = chartMap z 9 := by
  simp only [v734, a133, a733]
  ring

theorem a735 (z : Root.Vector) : v735 z = -1 := by
  simp only [v735]
  norm_num

theorem a736 (z : Root.Vector) : v736 z = (-1 : ℝ) * chartMap z 0 := by
  simp only [v736, a735, a61]

theorem a737 (z : Root.Vector) : v737 z = (-1 : ℝ) * chartMap z 0 + chartMap z 9 := by
  simp only [v737, a734, a736]
  ring

theorem a738 (z : Root.Vector) : v738 z = chartMap z 10 := by
  simp only [v738, a10, a127]
  ring

theorem a739 (z : Root.Vector) : v739 z = chartMap z 10 := by
  simp only [v739, a133, a738]
  ring

theorem a740 (z : Root.Vector) : v740 z = (-1 : ℝ) * chartMap z 1 := by
  simp only [v740, a735, a62]

theorem a741 (z : Root.Vector) : v741 z = (-1 : ℝ) * chartMap z 1 + chartMap z 10 := by
  simp only [v741, a739, a740]
  ring

theorem a742 (z : Root.Vector) : v742 z = -2 := by
  simp only [v742]
  norm_num

theorem a743 (z : Root.Vector) : v743 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v743, a742, a737]
  ring

theorem a744 (z : Root.Vector) : v744 z = 0 := by
  simp only [v744, a133, a741]
  ring

theorem a745 (z : Root.Vector) : v745 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v745, a743, a744]
  ring

theorem a746 (z : Root.Vector) : v746 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v746, a745, a212]
  ring

theorem a747 (z : Root.Vector) : v747 z = 0 := by
  simp only [v747, a133, a737]
  ring

theorem a748 (z : Root.Vector) : v748 z = -6 := by
  simp only [v748]
  norm_num

theorem a749 (z : Root.Vector) : v749 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 10 := by
  simp only [v749, a748, a741]
  ring

theorem a750 (z : Root.Vector) : v750 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 10 := by
  simp only [v750, a747, a749]
  ring

theorem a751 (z : Root.Vector) : v751 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 10 := by
  simp only [v751, a750, a212]
  ring

theorem a752 (z : Root.Vector) : v752 z = 0 := by
  simp only [v752, a747, a744]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v753 v754 v755 v756 v757 v758 v759 v760 v761 v762 v763 v764 v765 v766 v767 v768 v769 v770 v771 v772 v773 v774 v775 v776)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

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

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v777 v778 v779 v780 v781 v782 v783 v784 v785 v786 v787 v788 v789 v790 v791 v792 v793 v794 v795 v796 v797 v798 v799 v800)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a777 (z : Root.Vector) : v777 z = (-2 : ℝ) * chartMap z 6 + (2 : ℝ) * chartMap z 9 := by
  simp only [v777, a16, a764]
  ring

theorem a778 (z : Root.Vector) : v778 z = (-2 : ℝ) * chartMap z 6 + (2 : ℝ) * chartMap z 9 := by
  simp only [v778, a777, a768]
  ring

theorem a779 (z : Root.Vector) : v779 z = (-2 : ℝ) * chartMap z 6 + (2 : ℝ) * chartMap z 9 := by
  simp only [v779, a778, a212]
  ring

theorem a780 (z : Root.Vector) : v780 z = (-6 : ℝ) * chartMap z 7 + (6 : ℝ) * chartMap z 10 := by
  simp only [v780, a757, a766]
  ring

theorem a781 (z : Root.Vector) : v781 z = (-6 : ℝ) * chartMap z 7 + (6 : ℝ) * chartMap z 10 := by
  simp only [v781, a767, a780]
  ring

theorem a782 (z : Root.Vector) : v782 z = (-6 : ℝ) * chartMap z 7 + (6 : ℝ) * chartMap z 10 := by
  simp only [v782, a781, a212]
  ring

theorem a783 (z : Root.Vector) : v783 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v783, a769, a761]
  ring

theorem a784 (z : Root.Vector) : v784 z = (-1 : ℝ) * chartMap z 2 := by
  simp only [v784, a735, a77]

theorem a785 (z : Root.Vector) : v785 z = (-1 : ℝ) * chartMap z 2 + chartMap z 9 := by
  simp only [v785, a734, a784]
  ring

theorem a786 (z : Root.Vector) : v786 z = chartMap z 3 := by
  simp only [v786, a10, a82]
  ring

theorem a787 (z : Root.Vector) : v787 z = chartMap z 3 + chartMap z 10 := by
  simp only [v787, a739, a786]
  ring

theorem a788 (z : Root.Vector) : v788 z = 0 := by
  simp only [v788, a133, a785]
  ring

theorem a789 (z : Root.Vector) : v789 z = 0 := by
  simp only [v789, a133, a787]
  ring

theorem a790 (z : Root.Vector) : v790 z = 0 := by
  simp only [v790, a788, a789]
  ring

theorem a791 (z : Root.Vector) : v791 z = 0 := by
  simp only [v791, a790, a212]
  ring

theorem a792 (z : Root.Vector) : v792 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v792, a742, a785]
  ring

theorem a793 (z : Root.Vector) : v793 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v793, a792, a789]
  ring

theorem a794 (z : Root.Vector) : v794 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v794, a793, a212]
  ring

theorem a795 (z : Root.Vector) : v795 z = (6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 10 := by
  simp only [v795, a757, a787]
  ring

theorem a796 (z : Root.Vector) : v796 z = (6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 10 := by
  simp only [v796, a788, a795]
  ring

theorem a797 (z : Root.Vector) : v797 z = (6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 10 := by
  simp only [v797, a796, a212]
  ring

theorem a798 (z : Root.Vector) : v798 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 9 := by
  simp only [v798, a16, a785]
  ring

theorem a799 (z : Root.Vector) : v799 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 9 := by
  simp only [v799, a798, a789]
  ring

theorem a800 (z : Root.Vector) : v800 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 9 := by
  simp only [v800, a799, a212]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v801 v802 v803 v804 v805 v806 v807 v808 v809 v810 v811 v812 v813 v814 v815 v816 v817 v818 v819 v820 v821 v822 v823 v824)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a801 (z : Root.Vector) : v801 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v801, a790, a761]
  ring

theorem a802 (z : Root.Vector) : v802 z = chartMap z 11 := by
  simp only [v802, a10, a121]
  ring

theorem a803 (z : Root.Vector) : v803 z = chartMap z 11 := by
  simp only [v803, a133, a802]
  ring

theorem a804 (z : Root.Vector) : v804 z = (-1 : ℝ) * chartMap z 0 + chartMap z 11 := by
  simp only [v804, a803, a736]
  ring

theorem a805 (z : Root.Vector) : v805 z = chartMap z 12 := by
  simp only [v805, a10, a125]
  ring

theorem a806 (z : Root.Vector) : v806 z = chartMap z 12 := by
  simp only [v806, a133, a805]
  ring

theorem a807 (z : Root.Vector) : v807 z = (-1 : ℝ) * chartMap z 1 + chartMap z 12 := by
  simp only [v807, a806, a740]
  ring

theorem a808 (z : Root.Vector) : v808 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v808, a742, a804]
  ring

theorem a809 (z : Root.Vector) : v809 z = 0 := by
  simp only [v809, a133, a807]
  ring

theorem a810 (z : Root.Vector) : v810 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v810, a808, a809]
  ring

theorem a811 (z : Root.Vector) : v811 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v811, a810, a212]
  ring

theorem a812 (z : Root.Vector) : v812 z = 0 := by
  simp only [v812, a133, a804]
  ring

theorem a813 (z : Root.Vector) : v813 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 12 := by
  simp only [v813, a748, a807]
  ring

theorem a814 (z : Root.Vector) : v814 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 12 := by
  simp only [v814, a812, a813]
  ring

theorem a815 (z : Root.Vector) : v815 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 12 := by
  simp only [v815, a814, a212]
  ring

theorem a816 (z : Root.Vector) : v816 z = 0 := by
  simp only [v816, a812, a809]
  ring

theorem a817 (z : Root.Vector) : v817 z = 0 := by
  simp only [v817, a816, a212]
  ring

theorem a818 (z : Root.Vector) : v818 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 11 := by
  simp only [v818, a16, a804]
  ring

theorem a819 (z : Root.Vector) : v819 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 11 := by
  simp only [v819, a818, a809]
  ring

theorem a820 (z : Root.Vector) : v820 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 11 := by
  simp only [v820, a819, a212]
  ring

theorem a821 (z : Root.Vector) : v821 z = (-6 : ℝ) * chartMap z 1 + (6 : ℝ) * chartMap z 12 := by
  simp only [v821, a757, a807]
  ring

theorem a822 (z : Root.Vector) : v822 z = (-6 : ℝ) * chartMap z 1 + (6 : ℝ) * chartMap z 12 := by
  simp only [v822, a812, a821]
  ring

theorem a823 (z : Root.Vector) : v823 z = (-6 : ℝ) * chartMap z 1 + (6 : ℝ) * chartMap z 12 := by
  simp only [v823, a822, a212]
  ring

theorem a824 (z : Root.Vector) : v824 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v824, a816, a761]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v825 v826 v827 v828 v829 v830 v831 v832 v833 v834 v835 v836 v837 v838 v839 v840 v841 v842 v843 v844 v845 v846 v847 v848)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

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

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v849 v850 v851 v852 v853 v854 v855 v856 v857 v858 v859 v860 v861 v862 v863 v864 v865 v866 v867 v868 v869 v870 v871 v872)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a849 (z : Root.Vector) : v849 z = 0 := by
  simp only [v849, a848, a212]
  ring

theorem a850 (z : Root.Vector) : v850 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v850, a742, a845]
  ring

theorem a851 (z : Root.Vector) : v851 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v851, a850, a847]
  ring

theorem a852 (z : Root.Vector) : v852 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v852, a851, a212]
  ring

theorem a853 (z : Root.Vector) : v853 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 11 := by
  simp only [v853, a16, a845]
  ring

theorem a854 (z : Root.Vector) : v854 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 11 := by
  simp only [v854, a853, a847]
  ring

theorem a855 (z : Root.Vector) : v855 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 11 := by
  simp only [v855, a854, a212]
  ring

theorem a856 (z : Root.Vector) : v856 z = (6 : ℝ) * chartMap z 12 := by
  simp only [v856, a757, a806]

theorem a857 (z : Root.Vector) : v857 z = (6 : ℝ) * chartMap z 12 := by
  simp only [v857, a846, a856]
  ring

theorem a858 (z : Root.Vector) : v858 z = (6 : ℝ) * chartMap z 12 := by
  simp only [v858, a857, a212]
  ring

theorem a859 (z : Root.Vector) : v859 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v859, a848, a761]
  ring

theorem a860 (z : Root.Vector) : v860 z = (-1 / 2) := by
  simp only [v860]
  norm_num

theorem a861 (z : Root.Vector) : v861 z = ((-1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v861, a860, a128]

theorem a862 (z : Root.Vector) : v862 z = ((-1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v862, a133, a861]
  ring

theorem a863 (z : Root.Vector) : v863 z = (1 / 2) := by
  simp only [v863]
  norm_num

theorem a864 (z : Root.Vector) : v864 z = ((1 / 2) : ℝ) * chartMap z 4 := by
  simp only [v864, a863, a83]

theorem a865 (z : Root.Vector) : v865 z = ((1 / 2) : ℝ) * chartMap z 4 + ((-1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v865, a862, a864]
  ring

theorem a866 (z : Root.Vector) : v866 z = 0 := by
  simp only [v866, a133, a865]
  ring

theorem a867 (z : Root.Vector) : v867 z = 0 := by
  simp only [v867, a866]
  ring

theorem a868 (z : Root.Vector) : v868 z = 0 := by
  simp only [v868, a867, a212]
  ring

theorem a869 (z : Root.Vector) : v869 z = ((1 / 2) : ℝ) * chartMap z 4 + ((-1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v869, a10, a865]
  ring

theorem a870 (z : Root.Vector) : v870 z = ((3 / 2) : ℝ) * chartMap z 4 + ((-3 / 2) : ℝ) * chartMap z 13 := by
  simp only [v870, a12, a865]
  ring

theorem a871 (z : Root.Vector) : v871 z = (2 : ℝ) * chartMap z 4 + (-2 : ℝ) * chartMap z 13 := by
  simp only [v871, a869, a870]
  ring

theorem a872 (z : Root.Vector) : v872 z = (2 : ℝ) * chartMap z 4 + (-2 : ℝ) * chartMap z 13 := by
  simp only [v872, a871, a212]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v873 v874 v875 v876 v877 v878 v879 v880 v881 v882 v883 v884 v885 v886 v887 v888 v889 v890 v891 v892 v893 v894 v895)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a873 (z : Root.Vector) : v873 z = ((-1 / 2) : ℝ) * chartMap z 4 + ((1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v873, a735, a865]
  ring

theorem a874 (z : Root.Vector) : v874 z = -3 := by
  simp only [v874]
  norm_num

theorem a875 (z : Root.Vector) : v875 z = ((-3 / 2) : ℝ) * chartMap z 4 + ((3 / 2) : ℝ) * chartMap z 13 := by
  simp only [v875, a874, a865]
  ring

theorem a876 (z : Root.Vector) : v876 z = (-2 : ℝ) * chartMap z 4 + (2 : ℝ) * chartMap z 13 := by
  simp only [v876, a873, a875]
  ring

theorem a877 (z : Root.Vector) : v877 z = (-2 : ℝ) * chartMap z 4 + (2 : ℝ) * chartMap z 13 := by
  simp only [v877, a876, a212]
  ring

theorem a878 (z : Root.Vector) : v878 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v878, a867, a761]
  ring

theorem a879 (z : Root.Vector) : v879 z = (-1 : ℝ) * chartMap z 6 + ((-1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v879, a862, a763]
  ring

theorem a880 (z : Root.Vector) : v880 z = chartMap z 7 := by
  simp only [v880, a10, a86]
  ring

theorem a881 (z : Root.Vector) : v881 z = chartMap z 7 + ((-1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v881, a862, a880]
  ring

theorem a882 (z : Root.Vector) : v882 z = 0 := by
  simp only [v882, a133, a879]
  ring

theorem a883 (z : Root.Vector) : v883 z = 0 := by
  simp only [v883, a133, a881]
  ring

theorem a884 (z : Root.Vector) : v884 z = 0 := by
  simp only [v884, a882, a883]
  ring

theorem a885 (z : Root.Vector) : v885 z = 0 := by
  simp only [v885, a884, a212]
  ring

theorem a886 (z : Root.Vector) : v886 z = (2 : ℝ) * chartMap z 6 + chartMap z 13 := by
  simp only [v886, a742, a879]
  ring

theorem a887 (z : Root.Vector) : v887 z = (2 : ℝ) * chartMap z 6 + chartMap z 13 := by
  simp only [v887, a886, a883]
  ring

theorem a888 (z : Root.Vector) : v888 z = (2 : ℝ) * chartMap z 6 + chartMap z 13 := by
  simp only [v888, a887, a212]
  ring

theorem a889 (z : Root.Vector) : v889 z = (6 : ℝ) * chartMap z 7 + (-3 : ℝ) * chartMap z 13 := by
  simp only [v889, a757, a881]
  ring

theorem a890 (z : Root.Vector) : v890 z = (6 : ℝ) * chartMap z 7 + (-3 : ℝ) * chartMap z 13 := by
  simp only [v890, a882, a889]
  ring

theorem a891 (z : Root.Vector) : v891 z = (6 : ℝ) * chartMap z 7 + (-3 : ℝ) * chartMap z 13 := by
  simp only [v891, a890, a212]
  ring

theorem a892 (z : Root.Vector) : v892 z = chartMap z 6 + ((1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v892, a735, a879]
  ring

theorem a893 (z : Root.Vector) : v893 z = (-3 : ℝ) * chartMap z 7 + ((3 / 2) : ℝ) * chartMap z 13 := by
  simp only [v893, a874, a881]
  ring

theorem a894 (z : Root.Vector) : v894 z = chartMap z 6 + (-3 : ℝ) * chartMap z 7 + (2 : ℝ) * chartMap z 13 := by
  simp only [v894, a892, a893]
  ring

theorem a895 (z : Root.Vector) : v895 z = chartMap z 6 + (-3 : ℝ) * chartMap z 7 + (2 : ℝ) * chartMap z 13 := by
  simp only [v895, a894, a212]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v896 v897 v898 v899 v900 v901 v902 v903 v904 v905 v906 v907 v908 v909 v910 v911 v912 v913 v914 v915 v916 v917 v918 v919)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a896 (z : Root.Vector) : v896 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v896, a884, a761]
  ring

theorem a897 (z : Root.Vector) : v897 z = chartMap z 14 := by
  simp only [v897, a10, a130]
  ring

theorem a898 (z : Root.Vector) : v898 z = chartMap z 14 := by
  simp only [v898, a133, a897]
  ring

theorem a899 (z : Root.Vector) : v899 z = ((1 / 2) : ℝ) * chartMap z 5 := by
  simp only [v899, a863, a84]

theorem a900 (z : Root.Vector) : v900 z = ((1 / 2) : ℝ) * chartMap z 5 + chartMap z 14 := by
  simp only [v900, a898, a899]
  ring

theorem a901 (z : Root.Vector) : v901 z = ((-1 / 2) : ℝ) * chartMap z 5 := by
  simp only [v901, a860, a84]

theorem a902 (z : Root.Vector) : v902 z = ((-1 / 2) : ℝ) * chartMap z 5 := by
  simp only [v902, a133, a901]
  ring

theorem a903 (z : Root.Vector) : v903 z = 0 := by
  simp only [v903, a133, a900]
  ring

theorem a904 (z : Root.Vector) : v904 z = 0 := by
  simp only [v904, a133, a902]
  ring

theorem a905 (z : Root.Vector) : v905 z = 0 := by
  simp only [v905, a903, a904]
  ring

theorem a906 (z : Root.Vector) : v906 z = 0 := by
  simp only [v906, a905, a212]
  ring

theorem a907 (z : Root.Vector) : v907 z = ((1 / 2) : ℝ) * chartMap z 5 + chartMap z 14 := by
  simp only [v907, a10, a900]
  ring

theorem a908 (z : Root.Vector) : v908 z = ((3 / 2) : ℝ) * chartMap z 5 := by
  simp only [v908, a874, a902]
  ring

theorem a909 (z : Root.Vector) : v909 z = (2 : ℝ) * chartMap z 5 + chartMap z 14 := by
  simp only [v909, a907, a908]
  ring

theorem a910 (z : Root.Vector) : v910 z = (2 : ℝ) * chartMap z 5 + chartMap z 14 := by
  simp only [v910, a909, a212]
  ring

theorem a911 (z : Root.Vector) : v911 z = chartMap z 5 + (2 : ℝ) * chartMap z 14 := by
  simp only [v911, a16, a900]
  ring

theorem a912 (z : Root.Vector) : v912 z = chartMap z 5 + (2 : ℝ) * chartMap z 14 := by
  simp only [v912, a911, a904]
  ring

theorem a913 (z : Root.Vector) : v913 z = chartMap z 5 + (2 : ℝ) * chartMap z 14 := by
  simp only [v913, a912, a212]
  ring

theorem a914 (z : Root.Vector) : v914 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v914, a905, a761]
  ring

theorem a915 (z : Root.Vector) : v915 z = (-1 : ℝ) * chartMap z 8 + chartMap z 14 := by
  simp only [v915, a898, a844]
  ring

theorem a916 (z : Root.Vector) : v916 z = 0 := by
  simp only [v916, a133, a915]
  ring

theorem a917 (z : Root.Vector) : v917 z = 0 := by
  simp only [v917, a133]
  ring

theorem a918 (z : Root.Vector) : v918 z = 0 := by
  simp only [v918, a916, a917]
  ring

theorem a919 (z : Root.Vector) : v919 z = 0 := by
  simp only [v919, a918, a212]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v920 v921 v922 v923 v924 v925 v926 v927 v928 v929 v930 v931 v932 v933 v934 v935 v936 v937 v938 v939 v940 v941 v942 v943)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a920 (z : Root.Vector) : v920 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 14 := by
  simp only [v920, a742, a915]
  ring

theorem a921 (z : Root.Vector) : v921 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 14 := by
  simp only [v921, a920, a917]
  ring

theorem a922 (z : Root.Vector) : v922 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 14 := by
  simp only [v922, a921, a212]
  ring

theorem a923 (z : Root.Vector) : v923 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 14 := by
  simp only [v923, a16, a915]
  ring

theorem a924 (z : Root.Vector) : v924 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 14 := by
  simp only [v924, a923, a917]
  ring

theorem a925 (z : Root.Vector) : v925 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 14 := by
  simp only [v925, a924, a212]
  ring

theorem a926 (z : Root.Vector) : v926 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v926, a918, a761]
  ring

theorem a927 (z : Root.Vector) : v927 z = ((1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v927, a863, a132]

theorem a928 (z : Root.Vector) : v928 z = ((1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v928, a133, a927]
  ring

theorem a929 (z : Root.Vector) : v929 z = ((1 / 2) : ℝ) * chartMap z 5 + ((1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v929, a928, a899]
  ring

theorem a930 (z : Root.Vector) : v930 z = ((-1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v930, a860, a132]

theorem a931 (z : Root.Vector) : v931 z = ((-1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v931, a133, a930]
  ring

theorem a932 (z : Root.Vector) : v932 z = ((-1 / 2) : ℝ) * chartMap z 5 + ((-1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v932, a931, a901]
  ring

theorem a933 (z : Root.Vector) : v933 z = 0 := by
  simp only [v933, a133, a929]
  ring

theorem a934 (z : Root.Vector) : v934 z = 0 := by
  simp only [v934, a133, a932]
  ring

theorem a935 (z : Root.Vector) : v935 z = 0 := by
  simp only [v935, a933, a934]
  ring

theorem a936 (z : Root.Vector) : v936 z = 0 := by
  simp only [v936, a935, a212]
  ring

theorem a937 (z : Root.Vector) : v937 z = ((1 / 2) : ℝ) * chartMap z 5 + ((1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v937, a10, a929]
  ring

theorem a938 (z : Root.Vector) : v938 z = ((3 / 2) : ℝ) * chartMap z 5 + ((3 / 2) : ℝ) * chartMap z 15 := by
  simp only [v938, a874, a932]
  ring

theorem a939 (z : Root.Vector) : v939 z = (2 : ℝ) * chartMap z 5 + (2 : ℝ) * chartMap z 15 := by
  simp only [v939, a937, a938]
  ring

theorem a940 (z : Root.Vector) : v940 z = (2 : ℝ) * chartMap z 5 + (2 : ℝ) * chartMap z 15 := by
  simp only [v940, a939, a212]
  ring

theorem a941 (z : Root.Vector) : v941 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v941, a935, a761]
  ring

theorem a942 (z : Root.Vector) : v942 z = (-1 : ℝ) * chartMap z 6 + ((1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v942, a928, a763]
  ring

theorem a943 (z : Root.Vector) : v943 z = (-1 : ℝ) * chartMap z 7 + ((-1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v943, a931, a765]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v944 v945 v946 v947 v948 v949 v950 v951 v952 v953 v954 v955 v956 v957 v958 v959 v960 v961 v962 v963 v964 v965 v966 v967)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a944 (z : Root.Vector) : v944 z = 0 := by
  simp only [v944, a133, a942]
  ring

theorem a945 (z : Root.Vector) : v945 z = 0 := by
  simp only [v945, a133, a943]
  ring

theorem a946 (z : Root.Vector) : v946 z = 0 := by
  simp only [v946, a944, a945]
  ring

theorem a947 (z : Root.Vector) : v947 z = 0 := by
  simp only [v947, a946, a212]
  ring

theorem a948 (z : Root.Vector) : v948 z = (2 : ℝ) * chartMap z 6 + (-1 : ℝ) * chartMap z 15 := by
  simp only [v948, a742, a942]
  ring

theorem a949 (z : Root.Vector) : v949 z = (2 : ℝ) * chartMap z 6 + (-1 : ℝ) * chartMap z 15 := by
  simp only [v949, a948, a945]
  ring

theorem a950 (z : Root.Vector) : v950 z = (2 : ℝ) * chartMap z 6 + (-1 : ℝ) * chartMap z 15 := by
  simp only [v950, a949, a212]
  ring

theorem a951 (z : Root.Vector) : v951 z = (6 : ℝ) * chartMap z 7 + (3 : ℝ) * chartMap z 15 := by
  simp only [v951, a748, a943]
  ring

theorem a952 (z : Root.Vector) : v952 z = (6 : ℝ) * chartMap z 7 + (3 : ℝ) * chartMap z 15 := by
  simp only [v952, a944, a951]
  ring

theorem a953 (z : Root.Vector) : v953 z = (6 : ℝ) * chartMap z 7 + (3 : ℝ) * chartMap z 15 := by
  simp only [v953, a952, a212]
  ring

theorem a954 (z : Root.Vector) : v954 z = (-1 : ℝ) * chartMap z 6 + ((1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v954, a10, a942]
  ring

theorem a955 (z : Root.Vector) : v955 z = (3 : ℝ) * chartMap z 7 + ((3 / 2) : ℝ) * chartMap z 15 := by
  simp only [v955, a874, a943]
  ring

theorem a956 (z : Root.Vector) : v956 z = (-1 : ℝ) * chartMap z 6 + (3 : ℝ) * chartMap z 7 + (2 : ℝ) * chartMap z 15 := by
  simp only [v956, a954, a955]
  ring

theorem a957 (z : Root.Vector) : v957 z = (-1 : ℝ) * chartMap z 6 + (3 : ℝ) * chartMap z 7 + (2 : ℝ) * chartMap z 15 := by
  simp only [v957, a956, a212]
  ring

theorem a958 (z : Root.Vector) : v958 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v958, a946, a761]
  ring

theorem a959 (z : Root.Vector) : v959 z = 1 + (-1 : ℝ) * chartMap z 0 := by
  simp only [v959, a10, a736]

theorem a960 (z : Root.Vector) : v960 z = (-1 : ℝ) * chartMap z 1 := by
  simp only [v960, a133, a740]
  ring

theorem a961 (z : Root.Vector) : v961 z = -2 + (2 : ℝ) * chartMap z 0 := by
  simp only [v961, a742, a959]
  ring

theorem a962 (z : Root.Vector) : v962 z = 0 := by
  simp only [v962, a133, a960]
  ring

theorem a963 (z : Root.Vector) : v963 z = -2 + (2 : ℝ) * chartMap z 0 := by
  simp only [v963, a961, a962]
  ring

theorem a964 (z : Root.Vector) : v964 z = -2 + (2 : ℝ) * chartMap z 0 := by
  simp only [v964, a963, a212]
  ring

theorem a965 (z : Root.Vector) : v965 z = 0 := by
  simp only [v965, a133, a959]
  ring

theorem a966 (z : Root.Vector) : v966 z = (6 : ℝ) * chartMap z 1 := by
  simp only [v966, a748, a960]
  ring

theorem a967 (z : Root.Vector) : v967 z = (6 : ℝ) * chartMap z 1 := by
  simp only [v967, a965, a966]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v968 v969 v970 v971 v972 v973 v974 v975 v976 v977 v978 v979 v980 v981 v982 v983 v984 v985 v986 v987 v988 v989 v990 v991)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a968 (z : Root.Vector) : v968 z = (6 : ℝ) * chartMap z 1 := by
  simp only [v968, a967, a212]
  ring

theorem a969 (z : Root.Vector) : v969 z = 0 := by
  simp only [v969, a965, a962]
  ring

theorem a970 (z : Root.Vector) : v970 z = 0 := by
  simp only [v970, a969, a212]
  ring

theorem a971 (z : Root.Vector) : v971 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v971, a969, a761]
  ring

theorem a972 (z : Root.Vector) : v972 z = chartMap z 16 := by
  simp only [v972, a10, a71]
  ring

theorem a973 (z : Root.Vector) : v973 z = chartMap z 16 := by
  simp only [v973, a133, a972]
  ring

theorem a974 (z : Root.Vector) : v974 z = (-1 : ℝ) * chartMap z 0 + chartMap z 16 := by
  simp only [v974, a973, a736]
  ring

theorem a975 (z : Root.Vector) : v975 z = chartMap z 17 := by
  simp only [v975, a10, a73]
  ring

theorem a976 (z : Root.Vector) : v976 z = chartMap z 17 := by
  simp only [v976, a133, a975]
  ring

theorem a977 (z : Root.Vector) : v977 z = (-1 : ℝ) * chartMap z 1 + chartMap z 17 := by
  simp only [v977, a976, a740]
  ring

theorem a978 (z : Root.Vector) : v978 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 16 := by
  simp only [v978, a742, a974]
  ring

theorem a979 (z : Root.Vector) : v979 z = 0 := by
  simp only [v979, a133, a977]
  ring

theorem a980 (z : Root.Vector) : v980 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 16 := by
  simp only [v980, a978, a979]
  ring

theorem a981 (z : Root.Vector) : v981 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 16 := by
  simp only [v981, a980, a212]
  ring

theorem a982 (z : Root.Vector) : v982 z = 0 := by
  simp only [v982, a133, a974]
  ring

theorem a983 (z : Root.Vector) : v983 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 17 := by
  simp only [v983, a748, a977]
  ring

theorem a984 (z : Root.Vector) : v984 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 17 := by
  simp only [v984, a982, a983]
  ring

theorem a985 (z : Root.Vector) : v985 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 17 := by
  simp only [v985, a984, a212]
  ring

theorem a986 (z : Root.Vector) : v986 z = 0 := by
  simp only [v986, a982, a979]
  ring

theorem a987 (z : Root.Vector) : v987 z = 0 := by
  simp only [v987, a986, a212]
  ring

theorem a988 (z : Root.Vector) : v988 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 16 := by
  simp only [v988, a16, a974]
  ring

theorem a989 (z : Root.Vector) : v989 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 16 := by
  simp only [v989, a988, a979]
  ring

theorem a990 (z : Root.Vector) : v990 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 16 := by
  simp only [v990, a989, a212]
  ring

theorem a991 (z : Root.Vector) : v991 z = (-6 : ℝ) * chartMap z 1 + (6 : ℝ) * chartMap z 17 := by
  simp only [v991, a757, a977]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1001 v1002 v1003 v1004 v1005 v1006 v1007 v1008 v1009 v1010 v1011 v1012 v1013 v1014 v1015 v992 v993 v994 v995 v996 v997 v998 v999)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a992 (z : Root.Vector) : v992 z = (-6 : ℝ) * chartMap z 1 + (6 : ℝ) * chartMap z 17 := by
  simp only [v992, a982, a991]
  ring

theorem a993 (z : Root.Vector) : v993 z = (-6 : ℝ) * chartMap z 1 + (6 : ℝ) * chartMap z 17 := by
  simp only [v993, a992, a212]
  ring

theorem a994 (z : Root.Vector) : v994 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v994, a986, a761]
  ring

theorem a995 (z : Root.Vector) : v995 z = (-1 : ℝ) * chartMap z 2 + chartMap z 16 := by
  simp only [v995, a973, a784]
  ring

theorem a996 (z : Root.Vector) : v996 z = chartMap z 3 + chartMap z 17 := by
  simp only [v996, a976, a786]
  ring

theorem a997 (z : Root.Vector) : v997 z = 0 := by
  simp only [v997, a133, a995]
  ring

theorem a998 (z : Root.Vector) : v998 z = 0 := by
  simp only [v998, a133, a996]
  ring

theorem a999 (z : Root.Vector) : v999 z = 0 := by
  simp only [v999, a997, a998]
  ring

theorem a1000 (z : Root.Vector) : v1000 z = 0 := by
  simp only [v1000, a999, a212]
  ring

theorem a1001 (z : Root.Vector) : v1001 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 16 := by
  simp only [v1001, a742, a995]
  ring

theorem a1002 (z : Root.Vector) : v1002 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 16 := by
  simp only [v1002, a1001, a998]
  ring

theorem a1003 (z : Root.Vector) : v1003 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 16 := by
  simp only [v1003, a1002, a212]
  ring

theorem a1004 (z : Root.Vector) : v1004 z = (6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 17 := by
  simp only [v1004, a757, a996]
  ring

theorem a1005 (z : Root.Vector) : v1005 z = (6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 17 := by
  simp only [v1005, a997, a1004]
  ring

theorem a1006 (z : Root.Vector) : v1006 z = (6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 17 := by
  simp only [v1006, a1005, a212]
  ring

theorem a1007 (z : Root.Vector) : v1007 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 16 := by
  simp only [v1007, a16, a995]
  ring

theorem a1008 (z : Root.Vector) : v1008 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 16 := by
  simp only [v1008, a1007, a998]
  ring

theorem a1009 (z : Root.Vector) : v1009 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 16 := by
  simp only [v1009, a1008, a212]
  ring

theorem a1010 (z : Root.Vector) : v1010 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v1010, a999, a761]
  ring

theorem a1011 (z : Root.Vector) : v1011 z = chartMap z 18 := by
  simp only [v1011, a10, a100]
  ring

theorem a1012 (z : Root.Vector) : v1012 z = chartMap z 18 := by
  simp only [v1012, a133, a1011]
  ring

theorem a1013 (z : Root.Vector) : v1013 z = (-1 : ℝ) * chartMap z 2 + chartMap z 18 := by
  simp only [v1013, a1012, a784]
  ring

theorem a1014 (z : Root.Vector) : v1014 z = chartMap z 19 := by
  simp only [v1014, a10, a103]
  ring

theorem a1015 (z : Root.Vector) : v1015 z = chartMap z 19 := by
  simp only [v1015, a133, a1014]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1016 v1017 v1018 v1019 v1020 v1021 v1022 v1023 v1024 v1025 v1026 v1027 v1028 v1029 v1030 v1031 v1032 v1033 v1034 v1035 v1036 v1037 v1038 v1039)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a1016 (z : Root.Vector) : v1016 z = (-1 : ℝ) * chartMap z 3 := by
  simp only [v1016, a735, a82]

theorem a1017 (z : Root.Vector) : v1017 z = (-1 : ℝ) * chartMap z 3 + chartMap z 19 := by
  simp only [v1017, a1015, a1016]
  ring

theorem a1018 (z : Root.Vector) : v1018 z = 0 := by
  simp only [v1018, a133, a1013]
  ring

theorem a1019 (z : Root.Vector) : v1019 z = 0 := by
  simp only [v1019, a133, a1017]
  ring

theorem a1020 (z : Root.Vector) : v1020 z = 0 := by
  simp only [v1020, a1018, a1019]
  ring

theorem a1021 (z : Root.Vector) : v1021 z = 0 := by
  simp only [v1021, a1020, a212]
  ring

theorem a1022 (z : Root.Vector) : v1022 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 18 := by
  simp only [v1022, a742, a1013]
  ring

theorem a1023 (z : Root.Vector) : v1023 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 18 := by
  simp only [v1023, a1022, a1019]
  ring

theorem a1024 (z : Root.Vector) : v1024 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 18 := by
  simp only [v1024, a1023, a212]
  ring

theorem a1025 (z : Root.Vector) : v1025 z = (6 : ℝ) * chartMap z 3 + (-6 : ℝ) * chartMap z 19 := by
  simp only [v1025, a748, a1017]
  ring

theorem a1026 (z : Root.Vector) : v1026 z = (6 : ℝ) * chartMap z 3 + (-6 : ℝ) * chartMap z 19 := by
  simp only [v1026, a1018, a1025]
  ring

theorem a1027 (z : Root.Vector) : v1027 z = (6 : ℝ) * chartMap z 3 + (-6 : ℝ) * chartMap z 19 := by
  simp only [v1027, a1026, a212]
  ring

theorem a1028 (z : Root.Vector) : v1028 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 18 := by
  simp only [v1028, a16, a1013]
  ring

theorem a1029 (z : Root.Vector) : v1029 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 18 := by
  simp only [v1029, a1028, a1019]
  ring

theorem a1030 (z : Root.Vector) : v1030 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 18 := by
  simp only [v1030, a1029, a212]
  ring

theorem a1031 (z : Root.Vector) : v1031 z = (-6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 19 := by
  simp only [v1031, a757, a1017]
  ring

theorem a1032 (z : Root.Vector) : v1032 z = (-6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 19 := by
  simp only [v1032, a1018, a1031]
  ring

theorem a1033 (z : Root.Vector) : v1033 z = (-6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 19 := by
  simp only [v1033, a1032, a212]
  ring

theorem a1034 (z : Root.Vector) : v1034 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v1034, a1020, a761]
  ring

theorem a1035 (z : Root.Vector) : v1035 z = ((1 / 2) : ℝ) * chartMap z 4 + chartMap z 18 := by
  simp only [v1035, a1012, a864]
  ring

theorem a1036 (z : Root.Vector) : v1036 z = ((1 / 2) : ℝ) * chartMap z 4 + chartMap z 19 := by
  simp only [v1036, a1015, a864]
  ring

theorem a1037 (z : Root.Vector) : v1037 z = 0 := by
  simp only [v1037, a133, a1035]
  ring

theorem a1038 (z : Root.Vector) : v1038 z = 0 := by
  simp only [v1038, a133, a1036]
  ring

theorem a1039 (z : Root.Vector) : v1039 z = 0 := by
  simp only [v1039, a1037, a1038]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1040 v1041 v1042 v1043 v1044 v1045 v1046 v1047 v1048 v1049 v1050 v1051 v1052 v1053 v1054 v1055 v1056 v1057 v1058 v1059 v1060 v1061 v1062)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a1040 (z : Root.Vector) : v1040 z = 0 := by
  simp only [v1040, a1039, a212]
  ring

theorem a1041 (z : Root.Vector) : v1041 z = ((1 / 2) : ℝ) * chartMap z 4 + chartMap z 18 := by
  simp only [v1041, a10, a1035]
  ring

theorem a1042 (z : Root.Vector) : v1042 z = ((3 / 2) : ℝ) * chartMap z 4 + (3 : ℝ) * chartMap z 19 := by
  simp only [v1042, a12, a1036]
  ring

theorem a1043 (z : Root.Vector) : v1043 z = (2 : ℝ) * chartMap z 4 + chartMap z 18 + (3 : ℝ) * chartMap z 19 := by
  simp only [v1043, a1041, a1042]
  ring

theorem a1044 (z : Root.Vector) : v1044 z = (2 : ℝ) * chartMap z 4 + chartMap z 18 + (3 : ℝ) * chartMap z 19 := by
  simp only [v1044, a1043, a212]
  ring

theorem a1045 (z : Root.Vector) : v1045 z = chartMap z 4 + (2 : ℝ) * chartMap z 18 := by
  simp only [v1045, a16, a1035]
  ring

theorem a1046 (z : Root.Vector) : v1046 z = chartMap z 4 + (2 : ℝ) * chartMap z 18 := by
  simp only [v1046, a1045, a1038]
  ring

theorem a1047 (z : Root.Vector) : v1047 z = chartMap z 4 + (2 : ℝ) * chartMap z 18 := by
  simp only [v1047, a1046, a212]
  ring

theorem a1048 (z : Root.Vector) : v1048 z = (3 : ℝ) * chartMap z 4 + (6 : ℝ) * chartMap z 19 := by
  simp only [v1048, a757, a1036]
  ring

theorem a1049 (z : Root.Vector) : v1049 z = (3 : ℝ) * chartMap z 4 + (6 : ℝ) * chartMap z 19 := by
  simp only [v1049, a1037, a1048]
  ring

theorem a1050 (z : Root.Vector) : v1050 z = (3 : ℝ) * chartMap z 4 + (6 : ℝ) * chartMap z 19 := by
  simp only [v1050, a1049, a212]
  ring

theorem a1051 (z : Root.Vector) : v1051 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v1051, a1039, a761]
  ring

theorem a1052 (z : Root.Vector) : v1052 z = 0 := by
  simp only [v1052, a133, a973]
  ring

theorem a1053 (z : Root.Vector) : v1053 z = 0 := by
  simp only [v1053, a133, a976]
  ring

theorem a1054 (z : Root.Vector) : v1054 z = 0 := by
  simp only [v1054, a1052, a1053]
  ring

theorem a1055 (z : Root.Vector) : v1055 z = 0 := by
  simp only [v1055, a1054, a212]
  ring

theorem a1056 (z : Root.Vector) : v1056 z = (2 : ℝ) * chartMap z 16 := by
  simp only [v1056, a16, a973]

theorem a1057 (z : Root.Vector) : v1057 z = (2 : ℝ) * chartMap z 16 := by
  simp only [v1057, a1056, a1053]
  ring

theorem a1058 (z : Root.Vector) : v1058 z = (2 : ℝ) * chartMap z 16 := by
  simp only [v1058, a1057, a212]
  ring

theorem a1059 (z : Root.Vector) : v1059 z = (6 : ℝ) * chartMap z 17 := by
  simp only [v1059, a757, a976]

theorem a1060 (z : Root.Vector) : v1060 z = (6 : ℝ) * chartMap z 17 := by
  simp only [v1060, a1052, a1059]
  ring

theorem a1061 (z : Root.Vector) : v1061 z = (6 : ℝ) * chartMap z 17 := by
  simp only [v1061, a1060, a212]
  ring

theorem a1062 (z : Root.Vector) : v1062 z = 0 := by
  simp only [v1062, a133, a1012]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1063 v1064 v1065 v1066 v1067 v1068 v1069 v1070 v1071 v1072 v1073 v1074 v1075 v1076 v1077 v1078 v1079 v1082 v1083 v1084 v1085 v1086 v1087 v1092)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a1063 (z : Root.Vector) : v1063 z = 0 := by
  simp only [v1063, a133, a1015]
  ring

theorem a1064 (z : Root.Vector) : v1064 z = 0 := by
  simp only [v1064, a1062, a1063]
  ring

theorem a1065 (z : Root.Vector) : v1065 z = 0 := by
  simp only [v1065, a1064, a212]
  ring

theorem a1066 (z : Root.Vector) : v1066 z = (2 : ℝ) * chartMap z 18 := by
  simp only [v1066, a16, a1012]

theorem a1067 (z : Root.Vector) : v1067 z = (2 : ℝ) * chartMap z 18 := by
  simp only [v1067, a1066, a1063]
  ring

theorem a1068 (z : Root.Vector) : v1068 z = (2 : ℝ) * chartMap z 18 := by
  simp only [v1068, a1067, a212]
  ring

theorem a1069 (z : Root.Vector) : v1069 z = (6 : ℝ) * chartMap z 19 := by
  simp only [v1069, a757, a1015]

theorem a1070 (z : Root.Vector) : v1070 z = (6 : ℝ) * chartMap z 19 := by
  simp only [v1070, a1062, a1069]
  ring

theorem a1071 (z : Root.Vector) : v1071 z = (6 : ℝ) * chartMap z 19 := by
  simp only [v1071, a1070, a212]
  ring

theorem a1072 (z : Root.Vector) : v1072 z = 0 := by
  simp only [v1072, a10, a791]
  ring

theorem a1073 (z : Root.Vector) : v1073 z = 0 := by
  simp only [v1073, a133, a1072]
  ring

theorem a1074 (z : Root.Vector) : v1074 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v1074, a10, a794]
  ring

theorem a1075 (z : Root.Vector) : v1075 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v1075, a133, a1074]
  ring

theorem a1076 (z : Root.Vector) : v1076 z = (6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 10 := by
  simp only [v1076, a10, a797]
  ring

theorem a1077 (z : Root.Vector) : v1077 z = (6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 10 := by
  simp only [v1077, a133, a1076]
  ring

theorem a1078 (z : Root.Vector) : v1078 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 9 := by
  simp only [v1078, a10, a800]
  ring

theorem a1079 (z : Root.Vector) : v1079 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 9 := by
  simp only [v1079, a133, a1078]
  ring

theorem a1082 (z : Root.Vector) : v1082 z = 0 := by
  simp only [v1082, a10, a849]
  ring

theorem a1083 (z : Root.Vector) : v1083 z = 0 := by
  simp only [v1083, a133, a1082]
  ring

theorem a1084 (z : Root.Vector) : v1084 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v1084, a10, a852]
  ring

theorem a1085 (z : Root.Vector) : v1085 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v1085, a133, a1084]
  ring

theorem a1086 (z : Root.Vector) : v1086 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 11 := by
  simp only [v1086, a10, a855]
  ring

theorem a1087 (z : Root.Vector) : v1087 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 11 := by
  simp only [v1087, a133, a1086]
  ring

theorem a1092 (z : Root.Vector) : v1092 z = 0 := by
  simp only [v1092, a10, a868]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1093 v1094 v1095 v1096 v1097 v1100 v1101 v1104 v1105 v1106 v1107 v1110 v1111 v1114 v1115 v1118 v1119 v1120 v1121 v1122 v1123 v1126 v1127 v1128)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a1093 (z : Root.Vector) : v1093 z = 0 := by
  simp only [v1093, a133, a1092]
  ring

theorem a1094 (z : Root.Vector) : v1094 z = (2 : ℝ) * chartMap z 4 + (-2 : ℝ) * chartMap z 13 := by
  simp only [v1094, a10, a872]
  ring

theorem a1095 (z : Root.Vector) : v1095 z = (2 : ℝ) * chartMap z 4 + (-2 : ℝ) * chartMap z 13 := by
  simp only [v1095, a133, a1094]
  ring

theorem a1096 (z : Root.Vector) : v1096 z = (-2 : ℝ) * chartMap z 4 + (2 : ℝ) * chartMap z 13 := by
  simp only [v1096, a10, a877]
  ring

theorem a1097 (z : Root.Vector) : v1097 z = (-2 : ℝ) * chartMap z 4 + (2 : ℝ) * chartMap z 13 := by
  simp only [v1097, a133, a1096]
  ring

theorem a1100 (z : Root.Vector) : v1100 z = 0 := by
  simp only [v1100, a10, a885]
  ring

theorem a1101 (z : Root.Vector) : v1101 z = 0 := by
  simp only [v1101, a133, a1100]
  ring

theorem a1104 (z : Root.Vector) : v1104 z = (6 : ℝ) * chartMap z 7 + (-3 : ℝ) * chartMap z 13 := by
  simp only [v1104, a10, a891]
  ring

theorem a1105 (z : Root.Vector) : v1105 z = (6 : ℝ) * chartMap z 7 + (-3 : ℝ) * chartMap z 13 := by
  simp only [v1105, a133, a1104]
  ring

theorem a1106 (z : Root.Vector) : v1106 z = chartMap z 6 + (-3 : ℝ) * chartMap z 7 + (2 : ℝ) * chartMap z 13 := by
  simp only [v1106, a10, a895]
  ring

theorem a1107 (z : Root.Vector) : v1107 z = chartMap z 6 + (-3 : ℝ) * chartMap z 7 + (2 : ℝ) * chartMap z 13 := by
  simp only [v1107, a133, a1106]
  ring

theorem a1110 (z : Root.Vector) : v1110 z = 0 := by
  simp only [v1110, a10, a906]
  ring

theorem a1111 (z : Root.Vector) : v1111 z = 0 := by
  simp only [v1111, a133, a1110]
  ring

theorem a1114 (z : Root.Vector) : v1114 z = chartMap z 5 + (2 : ℝ) * chartMap z 14 := by
  simp only [v1114, a10, a913]
  ring

theorem a1115 (z : Root.Vector) : v1115 z = chartMap z 5 + (2 : ℝ) * chartMap z 14 := by
  simp only [v1115, a133, a1114]
  ring

theorem a1118 (z : Root.Vector) : v1118 z = 0 := by
  simp only [v1118, a10, a919]
  ring

theorem a1119 (z : Root.Vector) : v1119 z = 0 := by
  simp only [v1119, a133, a1118]
  ring

theorem a1120 (z : Root.Vector) : v1120 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 14 := by
  simp only [v1120, a10, a922]
  ring

theorem a1121 (z : Root.Vector) : v1121 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 14 := by
  simp only [v1121, a133, a1120]
  ring

theorem a1122 (z : Root.Vector) : v1122 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 14 := by
  simp only [v1122, a10, a925]
  ring

theorem a1123 (z : Root.Vector) : v1123 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 14 := by
  simp only [v1123, a133, a1122]
  ring

theorem a1126 (z : Root.Vector) : v1126 z = 0 := by
  simp only [v1126, a10, a936]
  ring

theorem a1127 (z : Root.Vector) : v1127 z = 0 := by
  simp only [v1127, a133, a1126]
  ring

theorem a1128 (z : Root.Vector) : v1128 z = (2 : ℝ) * chartMap z 5 + (2 : ℝ) * chartMap z 15 := by
  simp only [v1128, a10, a940]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1129 v1132 v1133 v1136 v1137 v1138 v1139 v1142 v1143 v1146 v1147 v1150 v1151 v1154 v1155 v1156 v1157 v1158 v1159 v1162 v1163 v1164 v1165 v1166)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a1129 (z : Root.Vector) : v1129 z = (2 : ℝ) * chartMap z 5 + (2 : ℝ) * chartMap z 15 := by
  simp only [v1129, a133, a1128]
  ring

theorem a1132 (z : Root.Vector) : v1132 z = 0 := by
  simp only [v1132, a10, a947]
  ring

theorem a1133 (z : Root.Vector) : v1133 z = 0 := by
  simp only [v1133, a133, a1132]
  ring

theorem a1136 (z : Root.Vector) : v1136 z = (6 : ℝ) * chartMap z 7 + (3 : ℝ) * chartMap z 15 := by
  simp only [v1136, a10, a953]
  ring

theorem a1137 (z : Root.Vector) : v1137 z = (6 : ℝ) * chartMap z 7 + (3 : ℝ) * chartMap z 15 := by
  simp only [v1137, a133, a1136]
  ring

theorem a1138 (z : Root.Vector) : v1138 z = (-1 : ℝ) * chartMap z 6 + (3 : ℝ) * chartMap z 7 + (2 : ℝ) * chartMap z 15 := by
  simp only [v1138, a10, a957]
  ring

theorem a1139 (z : Root.Vector) : v1139 z = (-1 : ℝ) * chartMap z 6 + (3 : ℝ) * chartMap z 7 + (2 : ℝ) * chartMap z 15 := by
  simp only [v1139, a133, a1138]
  ring

theorem a1142 (z : Root.Vector) : v1142 z = -2 + (2 : ℝ) * chartMap z 0 := by
  simp only [v1142, a10, a964]
  ring

theorem a1143 (z : Root.Vector) : v1143 z = -2 + (2 : ℝ) * chartMap z 0 := by
  simp only [v1143, a133, a1142]
  ring

theorem a1146 (z : Root.Vector) : v1146 z = 0 := by
  simp only [v1146, a10, a970]
  ring

theorem a1147 (z : Root.Vector) : v1147 z = 0 := by
  simp only [v1147, a133, a1146]
  ring

theorem a1150 (z : Root.Vector) : v1150 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 16 := by
  simp only [v1150, a10, a981]
  ring

theorem a1151 (z : Root.Vector) : v1151 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 16 := by
  simp only [v1151, a133, a1150]
  ring

theorem a1154 (z : Root.Vector) : v1154 z = 0 := by
  simp only [v1154, a10, a987]
  ring

theorem a1155 (z : Root.Vector) : v1155 z = 0 := by
  simp only [v1155, a133, a1154]
  ring

theorem a1156 (z : Root.Vector) : v1156 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 16 := by
  simp only [v1156, a10, a990]
  ring

theorem a1157 (z : Root.Vector) : v1157 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 16 := by
  simp only [v1157, a133, a1156]
  ring

theorem a1158 (z : Root.Vector) : v1158 z = (-6 : ℝ) * chartMap z 1 + (6 : ℝ) * chartMap z 17 := by
  simp only [v1158, a10, a993]
  ring

theorem a1159 (z : Root.Vector) : v1159 z = (-6 : ℝ) * chartMap z 1 + (6 : ℝ) * chartMap z 17 := by
  simp only [v1159, a133, a1158]
  ring

theorem a1162 (z : Root.Vector) : v1162 z = 0 := by
  simp only [v1162, a10, a1055]
  ring

theorem a1163 (z : Root.Vector) : v1163 z = 0 := by
  simp only [v1163, a133, a1162]
  ring

theorem a1164 (z : Root.Vector) : v1164 z = (2 : ℝ) * chartMap z 16 := by
  simp only [v1164, a10, a1058]
  ring

theorem a1165 (z : Root.Vector) : v1165 z = (2 : ℝ) * chartMap z 16 := by
  simp only [v1165, a133, a1164]
  ring

theorem a1166 (z : Root.Vector) : v1166 z = (6 : ℝ) * chartMap z 17 := by
  simp only [v1166, a10, a1061]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1167 v1168 v1169 v1170 v1171 v1172 v1173 v1174 v1175 v1176 v1177 v1181 v1182 v1183 v1186 v1187 v1188 v1189 v1190 v1191 v1192 v1193 v1194 v1202)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a1167 (z : Root.Vector) : v1167 z = (6 : ℝ) * chartMap z 17 := by
  simp only [v1167, a133, a1166]
  ring

theorem a1168 (z : Root.Vector) : v1168 z = 0 := by
  simp only [v1168, a10, a1065]
  ring

theorem a1169 (z : Root.Vector) : v1169 z = 0 := by
  simp only [v1169, a133, a1168]
  ring

theorem a1170 (z : Root.Vector) : v1170 z = (2 : ℝ) * chartMap z 18 := by
  simp only [v1170, a10, a1068]
  ring

theorem a1171 (z : Root.Vector) : v1171 z = (2 : ℝ) * chartMap z 18 := by
  simp only [v1171, a133, a1170]
  ring

theorem a1172 (z : Root.Vector) : v1172 z = (6 : ℝ) * chartMap z 19 := by
  simp only [v1172, a10, a1071]
  ring

theorem a1173 (z : Root.Vector) : v1173 z = (6 : ℝ) * chartMap z 19 := by
  simp only [v1173, a133, a1172]
  ring

theorem a1174 (z : Root.Vector) : v1174 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v1174, a10, a811]
  ring

theorem a1175 (z : Root.Vector) : v1175 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v1175, a133, a1174]
  ring

theorem a1176 (z : Root.Vector) : v1176 z = 0 := by
  simp only [v1176, a735, a770]
  ring

theorem a1177 (z : Root.Vector) : v1177 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v1177, a1175, a1176]
  ring

theorem a1181 (z : Root.Vector) : v1181 z = 0 := by
  simp only [v1181, a10, a817]
  ring

theorem a1182 (z : Root.Vector) : v1182 z = 0 := by
  simp only [v1182, a133, a1181]
  ring

theorem a1183 (z : Root.Vector) : v1183 z = 0 := by
  simp only [v1183, a1182, a1176]
  ring

theorem a1186 (z : Root.Vector) : v1186 z = (-6 : ℝ) * chartMap z 7 + (6 : ℝ) * chartMap z 10 := by
  simp only [v1186, a735, a776]
  ring

theorem a1187 (z : Root.Vector) : v1187 z = (-6 : ℝ) * chartMap z 7 + (6 : ℝ) * chartMap z 10 := by
  simp only [v1187, a1182, a1186]
  ring

theorem a1188 (z : Root.Vector) : v1188 z = (2 : ℝ) * chartMap z 6 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v1188, a735, a779]
  ring

theorem a1189 (z : Root.Vector) : v1189 z = (2 : ℝ) * chartMap z 6 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v1189, a1182, a1188]
  ring

theorem a1190 (z : Root.Vector) : v1190 z = (6 : ℝ) * chartMap z 7 + (-6 : ℝ) * chartMap z 10 := by
  simp only [v1190, a735, a782]
  ring

theorem a1191 (z : Root.Vector) : v1191 z = (6 : ℝ) * chartMap z 7 + (-6 : ℝ) * chartMap z 10 := by
  simp only [v1191, a1182, a1190]
  ring

theorem a1192 (z : Root.Vector) : v1192 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 11 := by
  simp only [v1192, a10, a820]
  ring

theorem a1193 (z : Root.Vector) : v1193 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 11 := by
  simp only [v1193, a133, a1192]
  ring

theorem a1194 (z : Root.Vector) : v1194 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 11 := by
  simp only [v1194, a1193, a1176]
  ring

theorem a1202 (z : Root.Vector) : v1202 z = 0 := by
  simp only [v1202, a10, a830]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1203 v1204 v1205 v1208 v1209 v1213 v1214 v1215 v1216 v1217 v1218 v1219 v1220 v1221 v1222 v1230 v1231 v1232 v1234 v1235 v1236 v1237 v1238 v1239)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a1203 (z : Root.Vector) : v1203 z = 0 := by
  simp only [v1203, a133, a1202]
  ring

theorem a1204 (z : Root.Vector) : v1204 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 9 := by
  simp only [v1204, a735, a746]
  ring

theorem a1205 (z : Root.Vector) : v1205 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 9 := by
  simp only [v1205, a1203, a1204]
  ring

theorem a1208 (z : Root.Vector) : v1208 z = 0 := by
  simp only [v1208, a735, a753]
  ring

theorem a1209 (z : Root.Vector) : v1209 z = 0 := by
  simp only [v1209, a1203, a1208]
  ring

theorem a1213 (z : Root.Vector) : v1213 z = (6 : ℝ) * chartMap z 7 + (-6 : ℝ) * chartMap z 12 := by
  simp only [v1213, a10, a836]
  ring

theorem a1214 (z : Root.Vector) : v1214 z = (6 : ℝ) * chartMap z 7 + (-6 : ℝ) * chartMap z 12 := by
  simp only [v1214, a133, a1213]
  ring

theorem a1215 (z : Root.Vector) : v1215 z = (6 : ℝ) * chartMap z 7 + (-6 : ℝ) * chartMap z 12 := by
  simp only [v1215, a1214, a1208]
  ring

theorem a1216 (z : Root.Vector) : v1216 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v1216, a735, a756]
  ring

theorem a1217 (z : Root.Vector) : v1217 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v1217, a1203, a1216]
  ring

theorem a1218 (z : Root.Vector) : v1218 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 10 := by
  simp only [v1218, a735, a760]
  ring

theorem a1219 (z : Root.Vector) : v1219 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 10 := by
  simp only [v1219, a1203, a1218]
  ring

theorem a1220 (z : Root.Vector) : v1220 z = (-2 : ℝ) * chartMap z 6 + (2 : ℝ) * chartMap z 11 := by
  simp only [v1220, a10, a839]
  ring

theorem a1221 (z : Root.Vector) : v1221 z = (-2 : ℝ) * chartMap z 6 + (2 : ℝ) * chartMap z 11 := by
  simp only [v1221, a133, a1220]
  ring

theorem a1222 (z : Root.Vector) : v1222 z = (-2 : ℝ) * chartMap z 6 + (2 : ℝ) * chartMap z 11 := by
  simp only [v1222, a1221, a1208]
  ring

theorem a1230 (z : Root.Vector) : v1230 z = 0 := by
  simp only [v1230, a10, a1000]
  ring

theorem a1231 (z : Root.Vector) : v1231 z = 0 := by
  simp only [v1231, a133, a1230]
  ring

theorem a1232 (z : Root.Vector) : v1232 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 9 := by
  simp only [v1232, a1231, a1204]
  ring

theorem a1234 (z : Root.Vector) : v1234 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 16 := by
  simp only [v1234, a10, a1003]
  ring

theorem a1235 (z : Root.Vector) : v1235 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 16 := by
  simp only [v1235, a133, a1234]
  ring

theorem a1236 (z : Root.Vector) : v1236 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 16 := by
  simp only [v1236, a1235, a1208]
  ring

theorem a1237 (z : Root.Vector) : v1237 z = (6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 17 := by
  simp only [v1237, a10, a1006]
  ring

theorem a1238 (z : Root.Vector) : v1238 z = (6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 17 := by
  simp only [v1238, a133, a1237]
  ring

theorem a1239 (z : Root.Vector) : v1239 z = (6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 17 := by
  simp only [v1239, a1238, a1208]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end
