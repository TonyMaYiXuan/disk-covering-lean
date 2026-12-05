module

public import DiskCovering.N27.Upper.Ranges.Block021
meta import DiskCovering.N27.Upper.Ranges.Block021
public import DiskCovering.N27.Upper.RangeData.Block022
meta import DiskCovering.N27.Upper.RangeData.Block022

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block022

def rows : Array IntervalCheckRow.Row := #[
  .add b163 b1782 b2816,
  .mul b1741 b2816 b2817,
  .mul b1784 b2815 b2818,
  .neg b2818 b2819,
  .add b2817 b2819 b2820,
  .add b246 b1882 b2821,
  .add b250 b1880 b2822,
  .add b254 b1882 b2823,
  .mul b1884 b2823 b2824,
  .mul b2821 b2822 b2825,
  .neg b2825 b2826,
  .add b2824 b2826 b2827,
  .add b124 b1880 b2828,
  .add b128 b1882 b2829,
  .mul b1884 b2829 b2830,
  .mul b2821 b2828 b2831,
  .neg b2831 b2832,
  .add b2830 b2832 b2833,
  .add b128 b1253 b2834,
  .mul b1759 b2834 b2835,
  .mul b1760 b2135 b2836,
  .neg b2836 b2837,
  .add b2835 b2837 b2838,
  .add b128 b1161 b2839,
  .mul b1860 b2839 b2840,
  .mul b1861 b2129 b2841,
  .neg b2841 b2842,
  .add b2840 b2842 b2843,
  .mul b1769 b2839 b2844,
  .mul b1770 b2129 b2845,
  .neg b2845 b2846,
  .add b2844 b2846 b2847,
  .add b128 b1807 b2848,
  .mul b1815 b2848 b2849,
  .mul b1816 b2150 b2850,
  .neg b2850 b2851,
  .add b2849 b2851 b2852,
  .mul b2777 b1770 b2853,
  .mul b2778 b1769 b2854,
  .neg b2854 b2855,
  .add b2853 b2855 b2856,
  .mul b2777 b2839 b2857,
  .mul b2778 b2129 b2858,
  .neg b2858 b2859,
  .add b2857 b2859 b2860,
  .add b181 b402 b2861,
  .add b198 b404 b2862,
  .add b124 b402 b2863,
  .add b128 b404 b2864,
  .mul b2861 b2864 b2865,
  .mul b2862 b2863 b2866,
  .neg b2866 b2867,
  .add b2865 b2867 b2868,
  .mul b1890 b2821 b2869,
  .mul b1891 b1884 b2870,
  .neg b2870 b2871,
  .add b2869 b2871 b2872,
  .mul b1890 b2829 b2873,
  .mul b1891 b2828 b2874,
  .neg b2874 b2875,
  .add b2873 b2875 b2876,
  .add b242 b1805 b2877,
  .add b246 b2109 b2878,
  .add b128 b2109 b2879,
  .mul b2877 b2879 b2880,
  .mul b2878 b2150 b2881,
  .neg b2881 b2882,
  .add b2880 b2882 b2883,
  .add b238 b2109 b2884,
  .mul b1809 b2878 b2885,
  .mul b2884 b2877 b2886,
  .neg b2886 b2887,
  .add b2885 b2887 b2888,
  .mul b1809 b2879 b2889,
  .mul b2884 b2150 b2890,
  .neg b2890 b2891,
  .add b2889 b2891 b2892,
  .add b124 b1233 b2893,
  .add b128 b1235 b2894,
  .mul b1243 b2894 b2895,
  .mul b1244 b2893 b2896,
  .neg b2896 b2897,
  .add b2895 b2897 b2898,
  .add b185 b370 b2899,
  .add b235 b368 b2900,
  .add b238 b370 b2901,
  .mul b372 b2901 b2902,
  .mul b2899 b2900 b2903,
  .neg b2903 b2904,
  .add b2902 b2904 b2905,
  .add b95 b368 b2906,
  .add b117 b370 b2907,
  .mul b372 b2907 b2908,
  .mul b2899 b2906 b2909,
  .neg b2909 b2910,
  .add b2908 b2910 b2911,
  .add b95 b1805 b2912,
  .add b117 b2109 b2913,
  .mul b1809 b2913 b2914,
  .mul b2884 b2912 b2915,
  .neg b2915 b2916,
  .add b2914 b2916 b2917,
  .add b95 b1233 b2918,
  .add b117 b1235 b2919,
  .mul b2893 b2919 b2920,
  .mul b2894 b2918 b2921,
  .neg b2921 b2922,
  .add b2920 b2922 b2923,
  .mul b1243 b2919 b2924,
  .mul b1244 b2918 b2925,
  .neg b2925 b2926,
  .add b2924 b2926 b2927,
  .add b95 b1151 b2928,
  .add b117 b1253 b2929,
  .mul b2135 b2929 b2930,
  .mul b2834 b2928 b2931,
  .neg b2931 b2932,
  .add b2930 b2932 b2933,
  .add b204 b368 b2934,
  .add b207 b370 b2935,
  .mul b2934 b2899 b2936,
  .mul b2935 b372 b2937,
  .neg b2937 b2938,
  .add b2936 b2938 b2939,
  .mul b2934 b2907 b2940,
  .mul b2935 b2906 b2941,
  .neg b2941 b2942,
  .add b2940 b2942 b2943]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block022

theorem range2816 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2816 (u2816 z) :=
  Interval.add (Block022.row_sound (0 : Fin 128)) (range163 z hz) (range1782 z hz)

theorem range2817 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2817 (u2817 z) :=
  Interval.mul (Block022.row_sound (1 : Fin 128)) (range1741 z hz) (range2816 z hz)

theorem range2818 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2818 (u2818 z) :=
  Interval.mul (Block022.row_sound (2 : Fin 128)) (range1784 z hz) (range2815 z hz)

theorem range2819 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2819 (u2819 z) :=
  Interval.neg (Block022.row_sound (3 : Fin 128)) (range2818 z hz)

theorem range2820 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2820 (u2820 z) :=
  Interval.add (Block022.row_sound (4 : Fin 128)) (range2817 z hz) (range2819 z hz)

theorem range2821 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2821 (u2821 z) :=
  Interval.add (Block022.row_sound (5 : Fin 128)) (range246 z hz) (range1882 z hz)

theorem range2822 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2822 (u2822 z) :=
  Interval.add (Block022.row_sound (6 : Fin 128)) (range250 z hz) (range1880 z hz)

theorem range2823 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2823 (u2823 z) :=
  Interval.add (Block022.row_sound (7 : Fin 128)) (range254 z hz) (range1882 z hz)

theorem range2824 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2824 (u2824 z) :=
  Interval.mul (Block022.row_sound (8 : Fin 128)) (range1884 z hz) (range2823 z hz)

theorem range2825 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2825 (u2825 z) :=
  Interval.mul (Block022.row_sound (9 : Fin 128)) (range2821 z hz) (range2822 z hz)

theorem range2826 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2826 (u2826 z) :=
  Interval.neg (Block022.row_sound (10 : Fin 128)) (range2825 z hz)

theorem range2827 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2827 (u2827 z) :=
  Interval.add (Block022.row_sound (11 : Fin 128)) (range2824 z hz) (range2826 z hz)

theorem range2828 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2828 (u2828 z) :=
  Interval.add (Block022.row_sound (12 : Fin 128)) (range124 z hz) (range1880 z hz)

theorem range2829 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2829 (u2829 z) :=
  Interval.add (Block022.row_sound (13 : Fin 128)) (range128 z hz) (range1882 z hz)

theorem range2830 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2830 (u2830 z) :=
  Interval.mul (Block022.row_sound (14 : Fin 128)) (range1884 z hz) (range2829 z hz)

theorem range2831 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2831 (u2831 z) :=
  Interval.mul (Block022.row_sound (15 : Fin 128)) (range2821 z hz) (range2828 z hz)

theorem range2832 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2832 (u2832 z) :=
  Interval.neg (Block022.row_sound (16 : Fin 128)) (range2831 z hz)

theorem range2833 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2833 (u2833 z) :=
  Interval.add (Block022.row_sound (17 : Fin 128)) (range2830 z hz) (range2832 z hz)

theorem range2834 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2834 (u2834 z) :=
  Interval.add (Block022.row_sound (18 : Fin 128)) (range128 z hz) (range1253 z hz)

theorem range2835 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2835 (u2835 z) :=
  Interval.mul (Block022.row_sound (19 : Fin 128)) (range1759 z hz) (range2834 z hz)

theorem range2836 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2836 (u2836 z) :=
  Interval.mul (Block022.row_sound (20 : Fin 128)) (range1760 z hz) (range2135 z hz)

theorem range2837 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2837 (u2837 z) :=
  Interval.neg (Block022.row_sound (21 : Fin 128)) (range2836 z hz)

theorem range2838 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2838 (u2838 z) :=
  Interval.add (Block022.row_sound (22 : Fin 128)) (range2835 z hz) (range2837 z hz)

theorem range2839 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2839 (u2839 z) :=
  Interval.add (Block022.row_sound (23 : Fin 128)) (range128 z hz) (range1161 z hz)

theorem range2840 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2840 (u2840 z) :=
  Interval.mul (Block022.row_sound (24 : Fin 128)) (range1860 z hz) (range2839 z hz)

theorem range2841 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2841 (u2841 z) :=
  Interval.mul (Block022.row_sound (25 : Fin 128)) (range1861 z hz) (range2129 z hz)

theorem range2842 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2842 (u2842 z) :=
  Interval.neg (Block022.row_sound (26 : Fin 128)) (range2841 z hz)

theorem range2843 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2843 (u2843 z) :=
  Interval.add (Block022.row_sound (27 : Fin 128)) (range2840 z hz) (range2842 z hz)

theorem range2844 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2844 (u2844 z) :=
  Interval.mul (Block022.row_sound (28 : Fin 128)) (range1769 z hz) (range2839 z hz)

theorem range2845 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2845 (u2845 z) :=
  Interval.mul (Block022.row_sound (29 : Fin 128)) (range1770 z hz) (range2129 z hz)

theorem range2846 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2846 (u2846 z) :=
  Interval.neg (Block022.row_sound (30 : Fin 128)) (range2845 z hz)

theorem range2847 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2847 (u2847 z) :=
  Interval.add (Block022.row_sound (31 : Fin 128)) (range2844 z hz) (range2846 z hz)

theorem range2848 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2848 (u2848 z) :=
  Interval.add (Block022.row_sound (32 : Fin 128)) (range128 z hz) (range1807 z hz)

theorem range2849 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2849 (u2849 z) :=
  Interval.mul (Block022.row_sound (33 : Fin 128)) (range1815 z hz) (range2848 z hz)

theorem range2850 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2850 (u2850 z) :=
  Interval.mul (Block022.row_sound (34 : Fin 128)) (range1816 z hz) (range2150 z hz)

theorem range2851 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2851 (u2851 z) :=
  Interval.neg (Block022.row_sound (35 : Fin 128)) (range2850 z hz)

theorem range2852 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2852 (u2852 z) :=
  Interval.add (Block022.row_sound (36 : Fin 128)) (range2849 z hz) (range2851 z hz)

theorem range2853 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2853 (u2853 z) :=
  Interval.mul (Block022.row_sound (37 : Fin 128)) (range2777 z hz) (range1770 z hz)

theorem range2854 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2854 (u2854 z) :=
  Interval.mul (Block022.row_sound (38 : Fin 128)) (range2778 z hz) (range1769 z hz)

theorem range2855 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2855 (u2855 z) :=
  Interval.neg (Block022.row_sound (39 : Fin 128)) (range2854 z hz)

theorem range2856 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2856 (u2856 z) :=
  Interval.add (Block022.row_sound (40 : Fin 128)) (range2853 z hz) (range2855 z hz)

theorem range2857 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2857 (u2857 z) :=
  Interval.mul (Block022.row_sound (41 : Fin 128)) (range2777 z hz) (range2839 z hz)

theorem range2858 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2858 (u2858 z) :=
  Interval.mul (Block022.row_sound (42 : Fin 128)) (range2778 z hz) (range2129 z hz)

theorem range2859 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2859 (u2859 z) :=
  Interval.neg (Block022.row_sound (43 : Fin 128)) (range2858 z hz)

theorem range2860 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2860 (u2860 z) :=
  Interval.add (Block022.row_sound (44 : Fin 128)) (range2857 z hz) (range2859 z hz)

theorem range2861 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2861 (u2861 z) :=
  Interval.add (Block022.row_sound (45 : Fin 128)) (range181 z hz) (range402 z hz)

theorem range2862 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2862 (u2862 z) :=
  Interval.add (Block022.row_sound (46 : Fin 128)) (range198 z hz) (range404 z hz)

theorem range2863 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2863 (u2863 z) :=
  Interval.add (Block022.row_sound (47 : Fin 128)) (range124 z hz) (range402 z hz)

theorem range2864 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2864 (u2864 z) :=
  Interval.add (Block022.row_sound (48 : Fin 128)) (range128 z hz) (range404 z hz)

theorem range2865 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2865 (u2865 z) :=
  Interval.mul (Block022.row_sound (49 : Fin 128)) (range2861 z hz) (range2864 z hz)

theorem range2866 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2866 (u2866 z) :=
  Interval.mul (Block022.row_sound (50 : Fin 128)) (range2862 z hz) (range2863 z hz)

theorem range2867 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2867 (u2867 z) :=
  Interval.neg (Block022.row_sound (51 : Fin 128)) (range2866 z hz)

theorem range2868 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2868 (u2868 z) :=
  Interval.add (Block022.row_sound (52 : Fin 128)) (range2865 z hz) (range2867 z hz)

theorem range2869 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2869 (u2869 z) :=
  Interval.mul (Block022.row_sound (53 : Fin 128)) (range1890 z hz) (range2821 z hz)

theorem range2870 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2870 (u2870 z) :=
  Interval.mul (Block022.row_sound (54 : Fin 128)) (range1891 z hz) (range1884 z hz)

theorem range2871 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2871 (u2871 z) :=
  Interval.neg (Block022.row_sound (55 : Fin 128)) (range2870 z hz)

theorem range2872 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2872 (u2872 z) :=
  Interval.add (Block022.row_sound (56 : Fin 128)) (range2869 z hz) (range2871 z hz)

theorem range2873 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2873 (u2873 z) :=
  Interval.mul (Block022.row_sound (57 : Fin 128)) (range1890 z hz) (range2829 z hz)

theorem range2874 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2874 (u2874 z) :=
  Interval.mul (Block022.row_sound (58 : Fin 128)) (range1891 z hz) (range2828 z hz)

theorem range2875 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2875 (u2875 z) :=
  Interval.neg (Block022.row_sound (59 : Fin 128)) (range2874 z hz)

theorem range2876 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2876 (u2876 z) :=
  Interval.add (Block022.row_sound (60 : Fin 128)) (range2873 z hz) (range2875 z hz)

theorem range2877 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2877 (u2877 z) :=
  Interval.add (Block022.row_sound (61 : Fin 128)) (range242 z hz) (range1805 z hz)

theorem range2878 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2878 (u2878 z) :=
  Interval.add (Block022.row_sound (62 : Fin 128)) (range246 z hz) (range2109 z hz)

theorem range2879 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2879 (u2879 z) :=
  Interval.add (Block022.row_sound (63 : Fin 128)) (range128 z hz) (range2109 z hz)

theorem range2880 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2880 (u2880 z) :=
  Interval.mul (Block022.row_sound (64 : Fin 128)) (range2877 z hz) (range2879 z hz)

theorem range2881 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2881 (u2881 z) :=
  Interval.mul (Block022.row_sound (65 : Fin 128)) (range2878 z hz) (range2150 z hz)

theorem range2882 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2882 (u2882 z) :=
  Interval.neg (Block022.row_sound (66 : Fin 128)) (range2881 z hz)

theorem range2883 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2883 (u2883 z) :=
  Interval.add (Block022.row_sound (67 : Fin 128)) (range2880 z hz) (range2882 z hz)

theorem range2884 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2884 (u2884 z) :=
  Interval.add (Block022.row_sound (68 : Fin 128)) (range238 z hz) (range2109 z hz)

theorem range2885 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2885 (u2885 z) :=
  Interval.mul (Block022.row_sound (69 : Fin 128)) (range1809 z hz) (range2878 z hz)

theorem range2886 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2886 (u2886 z) :=
  Interval.mul (Block022.row_sound (70 : Fin 128)) (range2884 z hz) (range2877 z hz)

theorem range2887 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2887 (u2887 z) :=
  Interval.neg (Block022.row_sound (71 : Fin 128)) (range2886 z hz)

theorem range2888 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2888 (u2888 z) :=
  Interval.add (Block022.row_sound (72 : Fin 128)) (range2885 z hz) (range2887 z hz)

theorem range2889 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2889 (u2889 z) :=
  Interval.mul (Block022.row_sound (73 : Fin 128)) (range1809 z hz) (range2879 z hz)

theorem range2890 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2890 (u2890 z) :=
  Interval.mul (Block022.row_sound (74 : Fin 128)) (range2884 z hz) (range2150 z hz)

theorem range2891 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2891 (u2891 z) :=
  Interval.neg (Block022.row_sound (75 : Fin 128)) (range2890 z hz)

theorem range2892 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2892 (u2892 z) :=
  Interval.add (Block022.row_sound (76 : Fin 128)) (range2889 z hz) (range2891 z hz)

theorem range2893 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2893 (u2893 z) :=
  Interval.add (Block022.row_sound (77 : Fin 128)) (range124 z hz) (range1233 z hz)

theorem range2894 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2894 (u2894 z) :=
  Interval.add (Block022.row_sound (78 : Fin 128)) (range128 z hz) (range1235 z hz)

theorem range2895 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2895 (u2895 z) :=
  Interval.mul (Block022.row_sound (79 : Fin 128)) (range1243 z hz) (range2894 z hz)

theorem range2896 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2896 (u2896 z) :=
  Interval.mul (Block022.row_sound (80 : Fin 128)) (range1244 z hz) (range2893 z hz)

theorem range2897 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2897 (u2897 z) :=
  Interval.neg (Block022.row_sound (81 : Fin 128)) (range2896 z hz)

theorem range2898 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2898 (u2898 z) :=
  Interval.add (Block022.row_sound (82 : Fin 128)) (range2895 z hz) (range2897 z hz)

theorem range2899 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2899 (u2899 z) :=
  Interval.add (Block022.row_sound (83 : Fin 128)) (range185 z hz) (range370 z hz)

theorem range2900 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2900 (u2900 z) :=
  Interval.add (Block022.row_sound (84 : Fin 128)) (range235 z hz) (range368 z hz)

theorem range2901 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2901 (u2901 z) :=
  Interval.add (Block022.row_sound (85 : Fin 128)) (range238 z hz) (range370 z hz)

theorem range2902 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2902 (u2902 z) :=
  Interval.mul (Block022.row_sound (86 : Fin 128)) (range372 z hz) (range2901 z hz)

theorem range2903 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2903 (u2903 z) :=
  Interval.mul (Block022.row_sound (87 : Fin 128)) (range2899 z hz) (range2900 z hz)

theorem range2904 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2904 (u2904 z) :=
  Interval.neg (Block022.row_sound (88 : Fin 128)) (range2903 z hz)

theorem range2905 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2905 (u2905 z) :=
  Interval.add (Block022.row_sound (89 : Fin 128)) (range2902 z hz) (range2904 z hz)

theorem range2906 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2906 (u2906 z) :=
  Interval.add (Block022.row_sound (90 : Fin 128)) (range95 z hz) (range368 z hz)

theorem range2907 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2907 (u2907 z) :=
  Interval.add (Block022.row_sound (91 : Fin 128)) (range117 z hz) (range370 z hz)

theorem range2908 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2908 (u2908 z) :=
  Interval.mul (Block022.row_sound (92 : Fin 128)) (range372 z hz) (range2907 z hz)

theorem range2909 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2909 (u2909 z) :=
  Interval.mul (Block022.row_sound (93 : Fin 128)) (range2899 z hz) (range2906 z hz)

theorem range2910 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2910 (u2910 z) :=
  Interval.neg (Block022.row_sound (94 : Fin 128)) (range2909 z hz)

theorem range2911 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2911 (u2911 z) :=
  Interval.add (Block022.row_sound (95 : Fin 128)) (range2908 z hz) (range2910 z hz)

theorem range2912 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2912 (u2912 z) :=
  Interval.add (Block022.row_sound (96 : Fin 128)) (range95 z hz) (range1805 z hz)

theorem range2913 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2913 (u2913 z) :=
  Interval.add (Block022.row_sound (97 : Fin 128)) (range117 z hz) (range2109 z hz)

theorem range2914 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2914 (u2914 z) :=
  Interval.mul (Block022.row_sound (98 : Fin 128)) (range1809 z hz) (range2913 z hz)

theorem range2915 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2915 (u2915 z) :=
  Interval.mul (Block022.row_sound (99 : Fin 128)) (range2884 z hz) (range2912 z hz)

theorem range2916 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2916 (u2916 z) :=
  Interval.neg (Block022.row_sound (100 : Fin 128)) (range2915 z hz)

theorem range2917 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2917 (u2917 z) :=
  Interval.add (Block022.row_sound (101 : Fin 128)) (range2914 z hz) (range2916 z hz)

theorem range2918 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2918 (u2918 z) :=
  Interval.add (Block022.row_sound (102 : Fin 128)) (range95 z hz) (range1233 z hz)

theorem range2919 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2919 (u2919 z) :=
  Interval.add (Block022.row_sound (103 : Fin 128)) (range117 z hz) (range1235 z hz)

theorem range2920 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2920 (u2920 z) :=
  Interval.mul (Block022.row_sound (104 : Fin 128)) (range2893 z hz) (range2919 z hz)

theorem range2921 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2921 (u2921 z) :=
  Interval.mul (Block022.row_sound (105 : Fin 128)) (range2894 z hz) (range2918 z hz)

theorem range2922 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2922 (u2922 z) :=
  Interval.neg (Block022.row_sound (106 : Fin 128)) (range2921 z hz)

theorem range2923 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2923 (u2923 z) :=
  Interval.add (Block022.row_sound (107 : Fin 128)) (range2920 z hz) (range2922 z hz)

theorem range2924 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2924 (u2924 z) :=
  Interval.mul (Block022.row_sound (108 : Fin 128)) (range1243 z hz) (range2919 z hz)

theorem range2925 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2925 (u2925 z) :=
  Interval.mul (Block022.row_sound (109 : Fin 128)) (range1244 z hz) (range2918 z hz)

theorem range2926 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2926 (u2926 z) :=
  Interval.neg (Block022.row_sound (110 : Fin 128)) (range2925 z hz)

theorem range2927 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2927 (u2927 z) :=
  Interval.add (Block022.row_sound (111 : Fin 128)) (range2924 z hz) (range2926 z hz)

theorem range2928 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2928 (u2928 z) :=
  Interval.add (Block022.row_sound (112 : Fin 128)) (range95 z hz) (range1151 z hz)

theorem range2929 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2929 (u2929 z) :=
  Interval.add (Block022.row_sound (113 : Fin 128)) (range117 z hz) (range1253 z hz)

theorem range2930 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2930 (u2930 z) :=
  Interval.mul (Block022.row_sound (114 : Fin 128)) (range2135 z hz) (range2929 z hz)

theorem range2931 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2931 (u2931 z) :=
  Interval.mul (Block022.row_sound (115 : Fin 128)) (range2834 z hz) (range2928 z hz)

theorem range2932 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2932 (u2932 z) :=
  Interval.neg (Block022.row_sound (116 : Fin 128)) (range2931 z hz)

theorem range2933 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2933 (u2933 z) :=
  Interval.add (Block022.row_sound (117 : Fin 128)) (range2930 z hz) (range2932 z hz)

theorem range2934 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2934 (u2934 z) :=
  Interval.add (Block022.row_sound (118 : Fin 128)) (range204 z hz) (range368 z hz)

theorem range2935 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2935 (u2935 z) :=
  Interval.add (Block022.row_sound (119 : Fin 128)) (range207 z hz) (range370 z hz)

theorem range2936 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2936 (u2936 z) :=
  Interval.mul (Block022.row_sound (120 : Fin 128)) (range2934 z hz) (range2899 z hz)

theorem range2937 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2937 (u2937 z) :=
  Interval.mul (Block022.row_sound (121 : Fin 128)) (range2935 z hz) (range372 z hz)

theorem range2938 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2938 (u2938 z) :=
  Interval.neg (Block022.row_sound (122 : Fin 128)) (range2937 z hz)

theorem range2939 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2939 (u2939 z) :=
  Interval.add (Block022.row_sound (123 : Fin 128)) (range2936 z hz) (range2938 z hz)

theorem range2940 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2940 (u2940 z) :=
  Interval.mul (Block022.row_sound (124 : Fin 128)) (range2934 z hz) (range2907 z hz)

theorem range2941 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2941 (u2941 z) :=
  Interval.mul (Block022.row_sound (125 : Fin 128)) (range2935 z hz) (range2906 z hz)

theorem range2942 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2942 (u2942 z) :=
  Interval.neg (Block022.row_sound (126 : Fin 128)) (range2941 z hz)

theorem range2943 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2943 (u2943 z) :=
  Interval.add (Block022.row_sound (127 : Fin 128)) (range2940 z hz) (range2942 z hz)

end DiskCovering.N27.Upper.Circuit
