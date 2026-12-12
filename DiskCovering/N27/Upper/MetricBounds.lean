module

public import DiskCovering.N27.Upper.MetricIdentities
public import DiskCovering.N27.Upper.Ranges

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace DiskCovering.N27.Upper.Circuit
open Ranges.Circuit (range1000 range1010 range1016 range1020 range1030 range1038 range1044 range1048 range1054 range1064 range1069 range1073 range1079 range1086 range1092 range1096 range1101 range1106 range1110 range1120 range1126 range1130 range1140 range1146 range1150 range1160 range1167 range1172 range1176 range1184 range1191 range1197 range1203 range1208 range1212 range1218 range1222 range1228 range1232 range1242 range1248 range1252 range1259 range1264 range1267 range1272 range1277 range1281 range1287 range1293 range1297 range1303 range1313 range1319 range1325 range1331 range1335 range1341 range1346 range1350 range1356 range1361 range1365 range1370 range1376 range1380 range1386 range1392 range1396 range1402 range1407 range1411 range1416 range1426 range1432 range1438 range1444 range1449 range1452 range1457 range1461 range1466 range1470 range1476 range1480 range1486 range1492 range1497 range1503 range1508 range1512 range1516 range1526 range1528 range1533 range1535 range1540 range1546 range1550 range1555 range1561 range1565 range1571 range1580 range1586 range1592 range1598 range1603 range1607 range1613 range1618 range1622 range1627 range1631 range1637 range1641 range1647 range1651 range1657 range1663 range1669 range1672 range1677 range1681 range1683 range1692 range1694 range1699 range1701 range1706 range1712 range1714 range1719 range1725 range1729 range1734 range1740 range1746 range1752 range1758 range1764 range1768 range1774 range1778 range1781 range1788 range1794 range1798 range1804 range1814 range1820 range1826 range1832 range1837 range1840 range1845 range1849 range1855 range1859 range1865 range1870 range1874 range1879 range1889 range1895 range1900 range1905 range1909 range1914 range1916 range1921 range1927 range1933 range1939 range1945 range1948 range1953 range1958 range1962 range1968 range1973 range1976 range1981 range1985 range1989 range1996 range2004 range2010 range2016 range2022 range2026 range2032 range2037 range2041 range2047 range2052 range2058 range2064 range2070 range2074 range2078 range2086 range2090 range2094 range2100 range2104 range2108 range2116 range2122 range2128 range2134 range2140 range2144 range2148 range2155 range2160 range2166 range2172 range2178 range2182 range2186 range2195 range2200 range2204 range2210 range2217 range2223 range2229 range2235 range2239 range2245 range2249 range2253 range2261 range2265 range2269 range2276 range2282 range2286 range2292 range2300 range2306 range2312 range2318 range2322 range2328 range2334 range2338 range2344 range2348 range2352 range2358 range2364 range2370 range2376 range2382 range2386 range2390 range2398 range2404 range2408 range2414 range2420 range2426 range2432 range2438 range2442 range2446 range2454 range2458 range2462 range2468 range2473 range2479 range2485 range2490 range2494 range2498 range2505 range2510 range2513 range2518 range2526 range2532 range2537 range2542 range2546 range2551 range2555 range2559 range2565 range2569 range2573 range2580 range2585 range2589 range2595 range2603 range2609 range2615 range2621 range2625 range2630 range2636 range2640 range2646 range2650 range2654 range2659 range2664 range2669 range2674 range2680 range2684 range2688 range2696 range2702 range2706 range2712 range2717 range2722 range2727 range2732 range2736 range2740 range2748 range2752 range2756 range2764 range2770 range2776 range2782 range2788 range2792 range2796 range2805 range2810 range2814 range2820 range2827 range2833 range2838 range2843 range2847 range2852 range2856 range2860 range2868 range2872 range2876 range2883 range2888 range2892 range2898 range2905 range2911 range2917 range2923 range2927 range2933 range2939 range2943 range2949 range2953 range2956 range2961 range2966 range2971 range2976 range2981 range2985 range2989 range2997 range3001 range3005 range3012 range3017 range3021 range3024 range3030 range3034 range3040 range3046 range3052 range3058 range3063 range3068 range3074 range3079 range3084 range3089 range3094 range3101 range3105 range3111 range3115 range3119 range3124 range3128 range3134 range3138 range3142 range3147 range3151 range3157 range3161 range3165 range3169 range3173 range3177 range3181 range3185 range3189 range3195 range3201 range3206 range3211 range3217 range322 range3222 range3228 range3234 range3240 range3246 range3252 range3258 range3264 range3270 range3276 range3282 range3288 range3293 range3298 range3303 range3309 range3314 range3319 range3325 range3330 range3335 range3341 range3347 range3351 range3356 range3360 range3364 range3368 range3372 range3376 range3380 range3384 range3388 range3392 range3396 range3400 range3404 range3408 range3412 range3416 range3425 range3431 range3439 range3447 range3455 range3463 range3471 range3479 range3487 range3495 range3503 range3511 range3519 range3527 range3535 range3543 range3551 range3559 range3567 range3575 range3583 range3591 range3599 range3607 range3615 range3623 range3631 range3639 range3647 range3655 range3663 range3671 range3679 range3687 range3695 range3703 range3711 range3719 range3727 range3735 range3743 range3751 range3759 range3767 range377 range3775 range3783 range3791 range3799 range411 range459 range509 range543 range585 range622 range656 range693 range735 range775 range813 range853 range887 range921 range954 range960 range964 range971 range976 range980 range990 range996)
open Geometry.Basic (cross)
open Geometry.Rod (orient)
open scoped Exact.Interval.ArithmeticDAG


noncomputable section
open DiskCovering.N27.Upper.Configuration Root.Chart

theorem interval_positive {i : Exact.Interval.Bounds} {x : ℝ}
    (h : Exact.Interval.Contains i x) (hp : (0 : ℚ) < i.lo) : 0 < x := by
  have hreal : (0 : ℝ) < (i.lo : ℝ) := by exact_mod_cast hp
  exact hreal.trans_le h.1

theorem orientation_0 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 34) (vertices z 35) (vertices z 27) := by
  have hv := orientation_0_identity z
  have hp : 0 < u954 z := interval_positive (range954 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 7)) (toPlane (weightedAnchors z 8)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_1 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 34) (vertices z 27) (vertices z 33) := by
  have hv := orientation_1_identity z
  have hp : 0 < u960 z := interval_positive (range960 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 7)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_2 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 34) (vertices z 35) (vertices z 33) := by
  have hv := orientation_2_identity z
  have hp : 0 < u964 z := interval_positive (range964 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 7)) (toPlane (weightedAnchors z 8)) (toPlane (weightedAnchors z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_3 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 35) (vertices z 27) (vertices z 33) := by
  have hv := orientation_3_identity z
  have hp : 0 < u971 z := interval_positive (range971 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 8)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_4 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 35) (vertices z 36) (vertices z 27) := by
  have hv := orientation_4_identity z
  have hp : 0 < u976 z := interval_positive (range976 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 8)) (toPlane (weightedAnchors z 9)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_5 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 35) (vertices z 36) (vertices z 33) := by
  have hv := orientation_5_identity z
  have hp : 0 < u980 z := interval_positive (range980 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 8)) (toPlane (weightedAnchors z 9)) (toPlane (weightedAnchors z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_6 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 36) (vertices z 27) (vertices z 33) := by
  have hv := orientation_6_identity z
  have hp : 0 < u990 z := interval_positive (range990 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 9)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_7 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 36) (vertices z 37) (vertices z 27) := by
  have hv := orientation_7_identity z
  have hp : 0 < u996 z := interval_positive (range996 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 9)) (toPlane (weightedAnchors z 10)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_8 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 36) (vertices z 37) (vertices z 33) := by
  have hv := orientation_8_identity z
  have hp : 0 < u1000 z := interval_positive (range1000 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 9)) (toPlane (weightedAnchors z 10)) (toPlane (weightedAnchors z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_9 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 37) (vertices z 27) (vertices z 33) := by
  have hv := orientation_9_identity z
  have hp : 0 < u1010 z := interval_positive (range1010 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 10)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_10 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 37) (vertices z 38) (vertices z 27) := by
  have hv := orientation_10_identity z
  have hp : 0 < u1016 z := interval_positive (range1016 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 10)) (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_11 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 37) (vertices z 38) (vertices z 33) := by
  have hv := orientation_11_identity z
  have hp : 0 < u1020 z := interval_positive (range1020 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 10)) (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_12 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 38) (vertices z 27) (vertices z 33) := by
  have hv := orientation_12_identity z
  have hp : 0 < u1030 z := interval_positive (range1030 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_13 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 38) (vertices z 27) := by
  have hv := orientation_13_identity z
  have hp : 0 < u1038 z := interval_positive (range1038 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_14 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 27) (vertices z 32) := by
  have hv := orientation_14_identity z
  have hp : 0 < u1044 z := interval_positive (range1044 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_15 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 38) (vertices z 32) := by
  have hv := orientation_15_identity z
  have hp : 0 < u1048 z := interval_positive (range1048 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_16 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 38) (vertices z 27) (vertices z 32) := by
  have hv := orientation_16_identity z
  have hp : 0 < u1054 z := interval_positive (range1054 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_17 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 38) (vertices z 27) := by
  have hv := orientation_17_identity z
  have hp : 0 < u1064 z := interval_positive (range1064 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_18 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 27) (vertices z 31) := by
  have hv := orientation_18_identity z
  have hp : 0 < u1069 z := interval_positive (range1069 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_19 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 38) (vertices z 31) := by
  have hv := orientation_19_identity z
  have hp : 0 < u1073 z := interval_positive (range1073 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_20 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 38) (vertices z 27) (vertices z 31) := by
  have hv := orientation_20_identity z
  have hp : 0 < u1079 z := interval_positive (range1079 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_21 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 38) (vertices z 27) := by
  have hv := orientation_21_identity z
  have hp : 0 < u1086 z := interval_positive (range1086 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_22 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 27) (vertices z 30) := by
  have hv := orientation_22_identity z
  have hp : 0 < u1092 z := interval_positive (range1092 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_23 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 38) (vertices z 30) := by
  have hv := orientation_23_identity z
  have hp : 0 < u1096 z := interval_positive (range1096 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_24 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 38) (vertices z 27) (vertices z 30) := by
  have hv := orientation_24_identity z
  have hp : 0 < u1101 z := interval_positive (range1101 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_25 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 38) (vertices z 39) (vertices z 27) := by
  have hv := orientation_25_identity z
  have hp : 0 < u1106 z := interval_positive (range1106 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 12)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_26 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 38) (vertices z 39) (vertices z 30) := by
  have hv := orientation_26_identity z
  have hp : 0 < u1110 z := interval_positive (range1110 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 12)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_27 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 39) (vertices z 27) (vertices z 30) := by
  have hv := orientation_27_identity z
  have hp : 0 < u1120 z := interval_positive (range1120 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 12)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_28 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 39) (vertices z 40) (vertices z 27) := by
  have hv := orientation_28_identity z
  have hp : 0 < u1126 z := interval_positive (range1126 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 12)) (toPlane (weightedAnchors z 13)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_29 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 39) (vertices z 40) (vertices z 30) := by
  have hv := orientation_29_identity z
  have hp : 0 < u1130 z := interval_positive (range1130 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 12)) (toPlane (weightedAnchors z 13)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_30 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 40) (vertices z 27) (vertices z 30) := by
  have hv := orientation_30_identity z
  have hp : 0 < u1140 z := interval_positive (range1140 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 13)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_31 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 40) (vertices z 41) (vertices z 27) := by
  have hv := orientation_31_identity z
  have hp : 0 < u1146 z := interval_positive (range1146 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 13)) (toPlane (weightedAnchors z 14)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_32 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 40) (vertices z 41) (vertices z 30) := by
  have hv := orientation_32_identity z
  have hp : 0 < u1150 z := interval_positive (range1150 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 13)) (toPlane (weightedAnchors z 14)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_33 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 41) (vertices z 27) (vertices z 30) := by
  have hv := orientation_33_identity z
  have hp : 0 < u1160 z := interval_positive (range1160 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 14)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_34 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 29) (vertices z 30) (vertices z 27) := by
  have hv := orientation_34_identity z
  have hp : 0 < u1167 z := interval_positive (range1167 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 2)) (toPlane (weightedAnchors z 3)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_35 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 29) (vertices z 27) (vertices z 28) := by
  have hv := orientation_35_identity z
  have hp : 0 < u1172 z := interval_positive (range1172 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 2)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_36 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 29) (vertices z 30) (vertices z 28) := by
  have hv := orientation_36_identity z
  have hp : 0 < u1176 z := interval_positive (range1176 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 2)) (toPlane (weightedAnchors z 3)) (toPlane (weightedAnchors z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_37 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 30) (vertices z 27) (vertices z 28) := by
  have hv := orientation_37_identity z
  have hp : 0 < u1184 z := interval_positive (range1184 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 3)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_38 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 30) (vertices z 38) (vertices z 39) := by
  have hv := orientation_38_identity z
  have hp : 0 < u1191 z := interval_positive (range1191 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 3)) (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_39 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 30) (vertices z 38) (vertices z 26) := by
  have hv := orientation_39_identity z
  have hp : 0 < u1197 z := interval_positive (range1197 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 3)) (toPlane (weightedAnchors z 11)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_40 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 38) (vertices z 39) (vertices z 26) := by
  have hv := orientation_40_identity z
  have hp : 0 < u1203 z := interval_positive (range1203 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 12)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_41 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 39) (vertices z 30) (vertices z 26) := by
  have hv := orientation_41_identity z
  have hp : 0 < u1208 z := interval_positive (range1208 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 12)) (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_42 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 39) (vertices z 40) (vertices z 26) := by
  have hv := orientation_42_identity z
  have hp : 0 < u1212 z := interval_positive (range1212 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 12)) (toPlane (weightedAnchors z 13)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_43 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 40) (vertices z 30) (vertices z 26) := by
  have hv := orientation_43_identity z
  have hp : 0 < u1218 z := interval_positive (range1218 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 13)) (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_44 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 40) (vertices z 41) (vertices z 26) := by
  have hv := orientation_44_identity z
  have hp : 0 < u1222 z := interval_positive (range1222 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 13)) (toPlane (weightedAnchors z 14)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_45 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 41) (vertices z 30) (vertices z 26) := by
  have hv := orientation_45_identity z
  have hp : 0 < u1228 z := interval_positive (range1228 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 14)) (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_46 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 41) (vertices z 27) (vertices z 26) := by
  have hv := orientation_46_identity z
  have hp : 0 < u1232 z := interval_positive (range1232 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 14)) (toPlane (weightedAnchors z 0)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_47 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 30) (vertices z 26) := by
  have hv := orientation_47_identity z
  have hp : 0 < u1242 z := interval_positive (range1242 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_48 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 28) (vertices z 30) := by
  have hv := orientation_48_identity z
  have hp : 0 < u1248 z := interval_positive (range1248 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 1)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_49 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 28) (vertices z 26) := by
  have hv := orientation_49_identity z
  have hp : 0 < u1252 z := interval_positive (range1252 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 1)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_50 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 28) (vertices z 30) (vertices z 26) := by
  have hv := orientation_50_identity z
  have hp : 0 < u1259 z := interval_positive (range1259 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 1)) (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_51 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 30) (vertices z 31) (vertices z 38) := by
  have hv := orientation_51_identity z
  have hp : 0 < u1264 z := interval_positive (range1264 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 3)) (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_52 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 30) (vertices z 31) (vertices z 26) := by
  have hv := orientation_52_identity z
  have hp : 0 < u1267 z := interval_positive (range1267 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 3)) (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_53 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 38) (vertices z 26) := by
  have hv := orientation_53_identity z
  have hp : 0 < u1272 z := interval_positive (range1272 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 11)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_54 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 32) (vertices z 38) := by
  have hv := orientation_54_identity z
  have hp : 0 < u1277 z := interval_positive (range1277 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_55 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 32) (vertices z 26) := by
  have hv := orientation_55_identity z
  have hp : 0 < u1281 z := interval_positive (range1281 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_56 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 38) (vertices z 26) := by
  have hv := orientation_56_identity z
  have hp : 0 < u1287 z := interval_positive (range1287 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 11)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_57 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 33) (vertices z 38) := by
  have hv := orientation_57_identity z
  have hp : 0 < u1293 z := interval_positive (range1293 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_58 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 33) (vertices z 26) := by
  have hv := orientation_58_identity z
  have hp : 0 < u1297 z := interval_positive (range1297 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_59 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 38) (vertices z 26) := by
  have hv := orientation_59_identity z
  have hp : 0 < u1303 z := interval_positive (range1303 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 11)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_60 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 33) (vertices z 38) := by
  have hv := orientation_60_identity z
  have hp : 0 < u1313 z := interval_positive (range1313 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_61 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 33) (vertices z 25) := by
  have hv := orientation_61_identity z
  have hp : 0 < u1319 z := interval_positive (range1319 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_62 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 38) (vertices z 25) := by
  have hv := orientation_62_identity z
  have hp : 0 < u1325 z := interval_positive (range1325 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 11)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_63 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 38) (vertices z 26) (vertices z 25) := by
  have hv := orientation_63_identity z
  have hp : 0 < u1331 z := interval_positive (range1331 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 11)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_64 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 38) (vertices z 39) (vertices z 25) := by
  have hv := orientation_64_identity z
  have hp : 0 < u1335 z := interval_positive (range1335 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 12)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_65 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 39) (vertices z 26) (vertices z 25) := by
  have hv := orientation_65_identity z
  have hp : 0 < u1341 z := interval_positive (range1341 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 12)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_66 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 37) (vertices z 38) := by
  have hv := orientation_66_identity z
  have hp : 0 < u1346 z := interval_positive (range1346 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 10)) (toPlane (weightedAnchors z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_67 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 37) (vertices z 25) := by
  have hv := orientation_67_identity z
  have hp : 0 < u1350 z := interval_positive (range1350 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 10)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_68 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 37) (vertices z 38) (vertices z 25) := by
  have hv := orientation_68_identity z
  have hp : 0 < u1356 z := interval_positive (range1356 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 10)) (toPlane (weightedAnchors z 11)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_69 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 36) (vertices z 37) := by
  have hv := orientation_69_identity z
  have hp : 0 < u1361 z := interval_positive (range1361 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 9)) (toPlane (weightedAnchors z 10))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_70 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 36) (vertices z 25) := by
  have hv := orientation_70_identity z
  have hp : 0 < u1365 z := interval_positive (range1365 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 9)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_71 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 36) (vertices z 37) (vertices z 25) := by
  have hv := orientation_71_identity z
  have hp : 0 < u1370 z := interval_positive (range1370 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 9)) (toPlane (weightedAnchors z 10)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_72 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 35) (vertices z 36) := by
  have hv := orientation_72_identity z
  have hp : 0 < u1376 z := interval_positive (range1376 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 8)) (toPlane (weightedAnchors z 9))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_73 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 35) (vertices z 25) := by
  have hv := orientation_73_identity z
  have hp : 0 < u1380 z := interval_positive (range1380 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 8)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_74 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 35) (vertices z 36) (vertices z 25) := by
  have hv := orientation_74_identity z
  have hp : 0 < u1386 z := interval_positive (range1386 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 8)) (toPlane (weightedAnchors z 9)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_75 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 32) (vertices z 33) := by
  have hv := orientation_75_identity z
  have hp : 0 < u1392 z := interval_positive (range1392 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_76 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 32) (vertices z 25) := by
  have hv := orientation_76_identity z
  have hp : 0 < u1396 z := interval_positive (range1396 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_77 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 33) (vertices z 25) := by
  have hv := orientation_77_identity z
  have hp : 0 < u1402 z := interval_positive (range1402 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_78 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 31) (vertices z 32) := by
  have hv := orientation_78_identity z
  have hp : 0 < u1407 z := interval_positive (range1407 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_79 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 31) (vertices z 25) := by
  have hv := orientation_79_identity z
  have hp : 0 < u1411 z := interval_positive (range1411 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_80 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 32) (vertices z 25) := by
  have hv := orientation_80_identity z
  have hp : 0 < u1416 z := interval_positive (range1416 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_81 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 33) (vertices z 35) := by
  have hv := orientation_81_identity z
  have hp : 0 < u1426 z := interval_positive (range1426 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 8))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_82 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 33) (vertices z 24) := by
  have hv := orientation_82_identity z
  have hp : 0 < u1432 z := interval_positive (range1432 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_83 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 35) (vertices z 24) := by
  have hv := orientation_83_identity z
  have hp : 0 < u1438 z := interval_positive (range1438 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 8)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_84 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 35) (vertices z 25) (vertices z 24) := by
  have hv := orientation_84_identity z
  have hp : 0 < u1444 z := interval_positive (range1444 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 8)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_85 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 34) (vertices z 35) := by
  have hv := orientation_85_identity z
  have hp : 0 < u1449 z := interval_positive (range1449 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 7)) (toPlane (weightedAnchors z 8))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_86 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 34) (vertices z 24) := by
  have hv := orientation_86_identity z
  have hp : 0 < u1452 z := interval_positive (range1452 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 7)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_87 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 34) (vertices z 35) (vertices z 24) := by
  have hv := orientation_87_identity z
  have hp : 0 < u1457 z := interval_positive (range1457 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 7)) (toPlane (weightedAnchors z 8)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_88 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 35) (vertices z 36) (vertices z 24) := by
  have hv := orientation_88_identity z
  have hp : 0 < u1461 z := interval_positive (range1461 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 8)) (toPlane (weightedAnchors z 9)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_89 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 36) (vertices z 25) (vertices z 24) := by
  have hv := orientation_89_identity z
  have hp : 0 < u1466 z := interval_positive (range1466 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 9)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_90 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 36) (vertices z 37) (vertices z 24) := by
  have hv := orientation_90_identity z
  have hp : 0 < u1470 z := interval_positive (range1470 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 9)) (toPlane (weightedAnchors z 10)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_91 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 37) (vertices z 25) (vertices z 24) := by
  have hv := orientation_91_identity z
  have hp : 0 < u1476 z := interval_positive (range1476 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 10)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_92 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 37) (vertices z 38) (vertices z 24) := by
  have hv := orientation_92_identity z
  have hp : 0 < u1480 z := interval_positive (range1480 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 10)) (toPlane (weightedAnchors z 11)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_93 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 38) (vertices z 25) (vertices z 24) := by
  have hv := orientation_93_identity z
  have hp : 0 < u1486 z := interval_positive (range1486 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 11)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_94 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 32) (vertices z 33) := by
  have hv := orientation_94_identity z
  have hp : 0 < u1492 z := interval_positive (range1492 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_95 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 32) (vertices z 23) := by
  have hv := orientation_95_identity z
  have hp : 0 < u1497 z := interval_positive (range1497 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_96 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 33) (vertices z 23) := by
  have hv := orientation_96_identity z
  have hp : 0 < u1503 z := interval_positive (range1503 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_97 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 25) (vertices z 23) := by
  have hv := orientation_97_identity z
  have hp : 0 < u1508 z := interval_positive (range1508 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_98 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 24) (vertices z 25) := by
  have hv := orientation_98_identity z
  have hp : 0 < u1512 z := interval_positive (range1512 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_99 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 24) (vertices z 23) := by
  have hv := orientation_99_identity z
  have hp : 0 < u1516 z := interval_positive (range1516 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_100 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 24) (vertices z 25) (vertices z 23) := by
  have hv := orientation_100_identity z
  have hp : 0 < u1526 z := interval_positive (range1526 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_101 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 34) (vertices z 23) := by
  have hv := orientation_101_identity z
  have hp : 0 < u1528 z := interval_positive (range1528 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 7)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_102 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 34) (vertices z 24) (vertices z 23) := by
  have hv := orientation_102_identity z
  have hp : 0 < u1533 z := interval_positive (range1533 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 7)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_103 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 34) (vertices z 35) (vertices z 23) := by
  have hv := orientation_103_identity z
  have hp : 0 < u1535 z := interval_positive (range1535 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 7)) (toPlane (weightedAnchors z 8)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_104 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 35) (vertices z 24) (vertices z 23) := by
  have hv := orientation_104_identity z
  have hp : 0 < u1540 z := interval_positive (range1540 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 8)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_105 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 31) (vertices z 32) := by
  have hv := orientation_105_identity z
  have hp : 0 < u1546 z := interval_positive (range1546 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_106 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 31) (vertices z 23) := by
  have hv := orientation_106_identity z
  have hp : 0 < u1550 z := interval_positive (range1550 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_107 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 32) (vertices z 23) := by
  have hv := orientation_107_identity z
  have hp : 0 < u1555 z := interval_positive (range1555 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_108 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 26) (vertices z 31) := by
  have hv := orientation_108_identity z
  have hp : 0 < u1561 z := interval_positive (range1561 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_109 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 26) (vertices z 23) := by
  have hv := orientation_109_identity z
  have hp : 0 < u1565 z := interval_positive (range1565 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_110 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 31) (vertices z 23) := by
  have hv := orientation_110_identity z
  have hp : 0 < u1571 z := interval_positive (range1571 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_111 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 23) (vertices z 26) (vertices z 31) := by
  have hv := orientation_111_identity z
  have hp : 0 < u1580 z := interval_positive (range1580 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_112 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 23) (vertices z 26) (vertices z 22) := by
  have hv := orientation_112_identity z
  have hp : 0 < u1586 z := interval_positive (range1586 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_113 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 31) (vertices z 22) := by
  have hv := orientation_113_identity z
  have hp : 0 < u1592 z := interval_positive (range1592 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_114 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 23) (vertices z 22) := by
  have hv := orientation_114_identity z
  have hp : 0 < u1598 z := interval_positive (range1598 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_115 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 23) (vertices z 25) (vertices z 26) := by
  have hv := orientation_115_identity z
  have hp : 0 < u1603 z := interval_positive (range1603 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_116 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 23) (vertices z 25) (vertices z 22) := by
  have hv := orientation_116_identity z
  have hp : 0 < u1607 z := interval_positive (range1607 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_117 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 26) (vertices z 22) := by
  have hv := orientation_117_identity z
  have hp : 0 < u1613 z := interval_positive (range1613 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_118 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 23) (vertices z 24) (vertices z 25) := by
  have hv := orientation_118_identity z
  have hp : 0 < u1618 z := interval_positive (range1618 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_119 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 23) (vertices z 24) (vertices z 22) := by
  have hv := orientation_119_identity z
  have hp : 0 < u1622 z := interval_positive (range1622 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_120 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 24) (vertices z 25) (vertices z 22) := by
  have hv := orientation_120_identity z
  have hp : 0 < u1627 z := interval_positive (range1627 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_121 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 32) (vertices z 22) := by
  have hv := orientation_121_identity z
  have hp : 0 < u1631 z := interval_positive (range1631 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_122 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 23) (vertices z 22) := by
  have hv := orientation_122_identity z
  have hp : 0 < u1637 z := interval_positive (range1637 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_123 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 33) (vertices z 22) := by
  have hv := orientation_123_identity z
  have hp : 0 < u1641 z := interval_positive (range1641 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_124 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 23) (vertices z 22) := by
  have hv := orientation_124_identity z
  have hp : 0 < u1647 z := interval_positive (range1647 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_125 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 34) (vertices z 22) := by
  have hv := orientation_125_identity z
  have hp : 0 < u1651 z := interval_positive (range1651 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 7)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_126 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 34) (vertices z 23) (vertices z 22) := by
  have hv := orientation_126_identity z
  have hp : 0 < u1657 z := interval_positive (range1657 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 7)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_127 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 30) (vertices z 31) := by
  have hv := orientation_127_identity z
  have hp : 0 < u1663 z := interval_positive (range1663 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 3)) (toPlane (weightedAnchors z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_128 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 30) (vertices z 21) := by
  have hv := orientation_128_identity z
  have hp : 0 < u1669 z := interval_positive (range1669 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_129 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 30) (vertices z 31) (vertices z 21) := by
  have hv := orientation_129_identity z
  have hp : 0 < u1672 z := interval_positive (range1672 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 3)) (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_130 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 26) (vertices z 21) := by
  have hv := orientation_130_identity z
  have hp : 0 < u1677 z := interval_positive (range1677 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_131 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 22) (vertices z 26) := by
  have hv := orientation_131_identity z
  have hp : 0 < u1681 z := interval_positive (range1681 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_132 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 22) (vertices z 21) := by
  have hv := orientation_132_identity z
  have hp : 0 < u1683 z := interval_positive (range1683 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_133 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 22) (vertices z 26) (vertices z 21) := by
  have hv := orientation_133_identity z
  have hp : 0 < u1692 z := interval_positive (range1692 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_134 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 32) (vertices z 21) := by
  have hv := orientation_134_identity z
  have hp : 0 < u1694 z := interval_positive (range1694 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_135 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 22) (vertices z 21) := by
  have hv := orientation_135_identity z
  have hp : 0 < u1699 z := interval_positive (range1699 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_136 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 33) (vertices z 21) := by
  have hv := orientation_136_identity z
  have hp : 0 < u1701 z := interval_positive (range1701 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_137 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 22) (vertices z 21) := by
  have hv := orientation_137_identity z
  have hp : 0 < u1706 z := interval_positive (range1706 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_138 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 22) (vertices z 25) (vertices z 26) := by
  have hv := orientation_138_identity z
  have hp : 0 < u1712 z := interval_positive (range1712 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_139 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 22) (vertices z 25) (vertices z 21) := by
  have hv := orientation_139_identity z
  have hp : 0 < u1714 z := interval_positive (range1714 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_140 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 26) (vertices z 21) := by
  have hv := orientation_140_identity z
  have hp : 0 < u1719 z := interval_positive (range1719 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_141 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 22) (vertices z 24) (vertices z 25) := by
  have hv := orientation_141_identity z
  have hp : 0 < u1725 z := interval_positive (range1725 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_142 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 22) (vertices z 24) (vertices z 21) := by
  have hv := orientation_142_identity z
  have hp : 0 < u1729 z := interval_positive (range1729 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_143 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 24) (vertices z 25) (vertices z 21) := by
  have hv := orientation_143_identity z
  have hp : 0 < u1734 z := interval_positive (range1734 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_144 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 28) (vertices z 30) := by
  have hv := orientation_144_identity z
  have hp : 0 < u1740 z := interval_positive (range1740 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 1)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_145 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 28) (vertices z 20) := by
  have hv := orientation_145_identity z
  have hp : 0 < u1746 z := interval_positive (range1746 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 1)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_146 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 28) (vertices z 30) (vertices z 20) := by
  have hv := orientation_146_identity z
  have hp : 0 < u1752 z := interval_positive (range1752 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 1)) (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_147 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 30) (vertices z 26) (vertices z 20) := by
  have hv := orientation_147_identity z
  have hp : 0 < u1758 z := interval_positive (range1758 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_148 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 28) (vertices z 29) (vertices z 30) := by
  have hv := orientation_148_identity z
  have hp : 0 < u1764 z := interval_positive (range1764 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 1)) (toPlane (weightedAnchors z 2)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_149 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 28) (vertices z 29) (vertices z 20) := by
  have hv := orientation_149_identity z
  have hp : 0 < u1768 z := interval_positive (range1768 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 1)) (toPlane (weightedAnchors z 2)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_150 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 29) (vertices z 30) (vertices z 20) := by
  have hv := orientation_150_identity z
  have hp : 0 < u1774 z := interval_positive (range1774 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 2)) (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_151 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 30) (vertices z 21) (vertices z 26) := by
  have hv := orientation_151_identity z
  have hp : 0 < u1778 z := interval_positive (range1778 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_152 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 30) (vertices z 21) (vertices z 20) := by
  have hv := orientation_152_identity z
  have hp : 0 < u1781 z := interval_positive (range1781 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_153 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 26) (vertices z 20) := by
  have hv := orientation_153_identity z
  have hp : 0 < u1788 z := interval_positive (range1788 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_154 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 27) (vertices z 28) := by
  have hv := orientation_154_identity z
  have hp : 0 < u1794 z := interval_positive (range1794 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_155 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 27) (vertices z 20) := by
  have hv := orientation_155_identity z
  have hp : 0 < u1798 z := interval_positive (range1798 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 0)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_156 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 28) (vertices z 20) := by
  have hv := orientation_156_identity z
  have hp : 0 < u1804 z := interval_positive (range1804 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 1)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_157 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 20) (vertices z 26) (vertices z 27) := by
  have hv := orientation_157_identity z
  have hp : 0 < u1814 z := interval_positive (range1814 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_158 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 20) (vertices z 26) (vertices z 19) := by
  have hv := orientation_158_identity z
  have hp : 0 < u1820 z := interval_positive (range1820 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_159 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 27) (vertices z 19) := by
  have hv := orientation_159_identity z
  have hp : 0 < u1826 z := interval_positive (range1826 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 0)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_160 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 20) (vertices z 19) := by
  have hv := orientation_160_identity z
  have hp : 0 < u1832 z := interval_positive (range1832 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_161 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 20) (vertices z 21) (vertices z 26) := by
  have hv := orientation_161_identity z
  have hp : 0 < u1837 z := interval_positive (range1837 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_162 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 20) (vertices z 21) (vertices z 19) := by
  have hv := orientation_162_identity z
  have hp : 0 < u1840 z := interval_positive (range1840 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_163 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 26) (vertices z 19) := by
  have hv := orientation_163_identity z
  have hp : 0 < u1845 z := interval_positive (range1845 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_164 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 28) (vertices z 19) := by
  have hv := orientation_164_identity z
  have hp : 0 < u1849 z := interval_positive (range1849 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 1)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_165 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 28) (vertices z 20) (vertices z 19) := by
  have hv := orientation_165_identity z
  have hp : 0 < u1855 z := interval_positive (range1855 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 1)) (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_166 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 28) (vertices z 29) (vertices z 19) := by
  have hv := orientation_166_identity z
  have hp : 0 < u1859 z := interval_positive (range1859 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 1)) (toPlane (weightedAnchors z 2)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_167 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 29) (vertices z 20) (vertices z 19) := by
  have hv := orientation_167_identity z
  have hp : 0 < u1865 z := interval_positive (range1865 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 2)) (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_168 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 41) (vertices z 27) := by
  have hv := orientation_168_identity z
  have hp : 0 < u1870 z := interval_positive (range1870 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 14)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_169 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 41) (vertices z 19) := by
  have hv := orientation_169_identity z
  have hp : 0 < u1874 z := interval_positive (range1874 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 14)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_170 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 41) (vertices z 27) (vertices z 19) := by
  have hv := orientation_170_identity z
  have hp : 0 < u1879 z := interval_positive (range1879 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 14)) (toPlane (weightedAnchors z 0)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_171 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 19) (vertices z 26) (vertices z 41) := by
  have hv := orientation_171_identity z
  have hp : 0 < u1889 z := interval_positive (range1889 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 14))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_172 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 19) (vertices z 26) (vertices z 18) := by
  have hv := orientation_172_identity z
  have hp : 0 < u1895 z := interval_positive (range1895 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 18))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_173 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 41) (vertices z 18) := by
  have hv := orientation_173_identity z
  have hp : 0 < u1900 z := interval_positive (range1900 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 14)) (toPlane (weightedCenters z 18))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_174 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 41) (vertices z 19) (vertices z 18) := by
  have hv := orientation_174_identity z
  have hp : 0 < u1905 z := interval_positive (range1905 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 14)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 18))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_175 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 41) (vertices z 27) (vertices z 18) := by
  have hv := orientation_175_identity z
  have hp : 0 < u1909 z := interval_positive (range1909 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 14)) (toPlane (weightedAnchors z 0)) (toPlane (weightedCenters z 18))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_176 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 19) (vertices z 18) := by
  have hv := orientation_176_identity z
  have hp : 0 < u1914 z := interval_positive (range1914 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 18))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_177 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 28) (vertices z 18) := by
  have hv := orientation_177_identity z
  have hp : 0 < u1916 z := interval_positive (range1916 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 1)) (toPlane (weightedCenters z 18))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_178 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 28) (vertices z 19) (vertices z 18) := by
  have hv := orientation_178_identity z
  have hp : 0 < u1921 z := interval_positive (range1921 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 1)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 18))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_179 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 24) (vertices z 25) := by
  have hv := orientation_179_identity z
  have hp : 0 < u1927 z := interval_positive (range1927 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_180 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 24) (vertices z 17) := by
  have hv := orientation_180_identity z
  have hp : 0 < u1933 z := interval_positive (range1933 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 17))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_181 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 24) (vertices z 25) (vertices z 17) := by
  have hv := orientation_181_identity z
  have hp : 0 < u1939 z := interval_positive (range1939 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 17))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_182 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 21) (vertices z 17) := by
  have hv := orientation_182_identity z
  have hp : 0 < u1945 z := interval_positive (range1945 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 17))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_183 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 26) (vertices z 17) := by
  have hv := orientation_183_identity z
  have hp : 0 < u1948 z := interval_positive (range1948 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 17))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_184 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 21) (vertices z 17) := by
  have hv := orientation_184_identity z
  have hp : 0 < u1953 z := interval_positive (range1953 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 17))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_185 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 22) (vertices z 24) := by
  have hv := orientation_185_identity z
  have hp : 0 < u1958 z := interval_positive (range1958 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_186 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 22) (vertices z 17) := by
  have hv := orientation_186_identity z
  have hp : 0 < u1962 z := interval_positive (range1962 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 17))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_187 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 22) (vertices z 24) (vertices z 17) := by
  have hv := orientation_187_identity z
  have hp : 0 < u1968 z := interval_positive (range1968 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 17))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_188 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 22) (vertices z 23) (vertices z 24) := by
  have hv := orientation_188_identity z
  have hp : 0 < u1973 z := interval_positive (range1973 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_189 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 22) (vertices z 23) (vertices z 17) := by
  have hv := orientation_189_identity z
  have hp : 0 < u1976 z := interval_positive (range1976 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 17))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_190 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 23) (vertices z 24) (vertices z 17) := by
  have hv := orientation_190_identity z
  have hp : 0 < u1981 z := interval_positive (range1981 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 17))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_191 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 19) (vertices z 21) := by
  have hv := orientation_191_identity z
  have hp : 0 < u1985 z := interval_positive (range1985 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_192 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 19) (vertices z 17) := by
  have hv := orientation_192_identity z
  have hp : 0 < u1989 z := interval_positive (range1989 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 17))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_193 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 19) (vertices z 21) (vertices z 17) := by
  have hv := orientation_193_identity z
  have hp : 0 < u1996 z := interval_positive (range1996 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 17))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_194 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 17) (vertices z 19) (vertices z 21) := by
  have hv := orientation_194_identity z
  have hp : 0 < u2004 z := interval_positive (range2004 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 17)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_195 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 17) (vertices z 19) (vertices z 16) := by
  have hv := orientation_195_identity z
  have hp : 0 < u2010 z := interval_positive (range2010 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 17)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 16))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_196 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 19) (vertices z 21) (vertices z 16) := by
  have hv := orientation_196_identity z
  have hp : 0 < u2016 z := interval_positive (range2016 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 16))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_197 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 17) (vertices z 16) := by
  have hv := orientation_197_identity z
  have hp : 0 < u2022 z := interval_positive (range2022 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 17)) (toPlane (weightedCenters z 16))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_198 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 22) (vertices z 16) := by
  have hv := orientation_198_identity z
  have hp : 0 < u2026 z := interval_positive (range2026 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 16))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_199 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 22) (vertices z 17) (vertices z 16) := by
  have hv := orientation_199_identity z
  have hp : 0 < u2032 z := interval_positive (range2032 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 17)) (toPlane (weightedCenters z 16))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_200 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 19) (vertices z 20) (vertices z 21) := by
  have hv := orientation_200_identity z
  have hp : 0 < u2037 z := interval_positive (range2037 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_201 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 19) (vertices z 20) (vertices z 16) := by
  have hv := orientation_201_identity z
  have hp : 0 < u2041 z := interval_positive (range2041 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 16))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_202 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 20) (vertices z 21) (vertices z 16) := by
  have hv := orientation_202_identity z
  have hp : 0 < u2047 z := interval_positive (range2047 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 16))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_203 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 17) (vertices z 26) (vertices z 19) := by
  have hv := orientation_203_identity z
  have hp : 0 < u2052 z := interval_positive (range2052 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 17)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_204 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 17) (vertices z 26) (vertices z 15) := by
  have hv := orientation_204_identity z
  have hp : 0 < u2058 z := interval_positive (range2058 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 17)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 15))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_205 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 19) (vertices z 15) := by
  have hv := orientation_205_identity z
  have hp : 0 < u2064 z := interval_positive (range2064 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 15))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_206 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 19) (vertices z 17) (vertices z 15) := by
  have hv := orientation_206_identity z
  have hp : 0 < u2070 z := interval_positive (range2070 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 17)) (toPlane (weightedCenters z 15))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_207 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 19) (vertices z 16) (vertices z 17) := by
  have hv := orientation_207_identity z
  have hp : 0 < u2074 z := interval_positive (range2074 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 16)) (toPlane (weightedCenters z 17))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_208 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 19) (vertices z 16) (vertices z 15) := by
  have hv := orientation_208_identity z
  have hp : 0 < u2078 z := interval_positive (range2078 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 16)) (toPlane (weightedCenters z 15))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_209 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 16) (vertices z 17) (vertices z 15) := by
  have hv := orientation_209_identity z
  have hp : 0 < u2086 z := interval_positive (range2086 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 16)) (toPlane (weightedCenters z 17)) (toPlane (weightedCenters z 15))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_210 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 17) (vertices z 25) (vertices z 26) := by
  have hv := orientation_210_identity z
  have hp : 0 < u2090 z := interval_positive (range2090 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 17)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_211 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 17) (vertices z 25) (vertices z 15) := by
  have hv := orientation_211_identity z
  have hp : 0 < u2094 z := interval_positive (range2094 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 17)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 15))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_212 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 26) (vertices z 15) := by
  have hv := orientation_212_identity z
  have hp : 0 < u2100 z := interval_positive (range2100 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 15))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_213 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 18) (vertices z 19) := by
  have hv := orientation_213_identity z
  have hp : 0 < u2104 z := interval_positive (range2104 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_214 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 18) (vertices z 15) := by
  have hv := orientation_214_identity z
  have hp : 0 < u2108 z := interval_positive (range2108 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 15))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_215 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 18) (vertices z 19) (vertices z 15) := by
  have hv := orientation_215_identity z
  have hp : 0 < u2116 z := interval_positive (range2116 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 15))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_216 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 40) (vertices z 41) := by
  have hv := orientation_216_identity z
  have hp : 0 < u2122 z := interval_positive (range2122 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 13)) (toPlane (weightedAnchors z 14))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_217 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 40) (vertices z 14) := by
  have hv := orientation_217_identity z
  have hp : 0 < u2128 z := interval_positive (range2128 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 13)) (toPlane (weightedCenters z 14))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_218 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 40) (vertices z 41) (vertices z 14) := by
  have hv := orientation_218_identity z
  have hp : 0 < u2134 z := interval_positive (range2134 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 13)) (toPlane (weightedAnchors z 14)) (toPlane (weightedCenters z 14))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_219 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 41) (vertices z 26) (vertices z 14) := by
  have hv := orientation_219_identity z
  have hp : 0 < u2140 z := interval_positive (range2140 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 14)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 14))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_220 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 41) (vertices z 18) (vertices z 26) := by
  have hv := orientation_220_identity z
  have hp : 0 < u2144 z := interval_positive (range2144 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 14)) (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_221 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 41) (vertices z 18) (vertices z 14) := by
  have hv := orientation_221_identity z
  have hp : 0 < u2148 z := interval_positive (range2148 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 14)) (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 14))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_222 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 18) (vertices z 26) (vertices z 14) := by
  have hv := orientation_222_identity z
  have hp : 0 < u2155 z := interval_positive (range2155 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 14))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_223 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 39) (vertices z 40) := by
  have hv := orientation_223_identity z
  have hp : 0 < u2160 z := interval_positive (range2160 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 12)) (toPlane (weightedAnchors z 13))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_224 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 39) (vertices z 13) := by
  have hv := orientation_224_identity z
  have hp : 0 < u2166 z := interval_positive (range2166 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedAnchors z 12)) (toPlane (weightedCenters z 13))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_225 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 39) (vertices z 40) (vertices z 13) := by
  have hv := orientation_225_identity z
  have hp : 0 < u2172 z := interval_positive (range2172 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 12)) (toPlane (weightedAnchors z 13)) (toPlane (weightedCenters z 13))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_226 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 40) (vertices z 26) (vertices z 13) := by
  have hv := orientation_226_identity z
  have hp : 0 < u2178 z := interval_positive (range2178 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 13)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 13))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_227 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 40) (vertices z 14) (vertices z 26) := by
  have hv := orientation_227_identity z
  have hp : 0 < u2182 z := interval_positive (range2182 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 13)) (toPlane (weightedCenters z 14)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_228 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 40) (vertices z 14) (vertices z 13) := by
  have hv := orientation_228_identity z
  have hp : 0 < u2186 z := interval_positive (range2186 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 13)) (toPlane (weightedCenters z 14)) (toPlane (weightedCenters z 13))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_229 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 14) (vertices z 26) (vertices z 13) := by
  have hv := orientation_229_identity z
  have hp : 0 < u2195 z := interval_positive (range2195 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 14)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 13))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_230 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 14) (vertices z 18) (vertices z 26) := by
  have hv := orientation_230_identity z
  have hp : 0 < u2200 z := interval_positive (range2200 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 14)) (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_231 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 14) (vertices z 18) (vertices z 13) := by
  have hv := orientation_231_identity z
  have hp : 0 < u2204 z := interval_positive (range2204 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 14)) (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 13))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_232 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 18) (vertices z 26) (vertices z 13) := by
  have hv := orientation_232_identity z
  have hp : 0 < u2210 z := interval_positive (range2210 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 13))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_233 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 38) (vertices z 39) := by
  have hv := orientation_233_identity z
  have hp : 0 < u2217 z := interval_positive (range2217 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_234 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 38) (vertices z 12) := by
  have hv := orientation_234_identity z
  have hp : 0 < u2223 z := interval_positive (range2223 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedAnchors z 11)) (toPlane (weightedCenters z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_235 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 38) (vertices z 39) (vertices z 12) := by
  have hv := orientation_235_identity z
  have hp : 0 < u2229 z := interval_positive (range2229 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 12)) (toPlane (weightedCenters z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_236 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 39) (vertices z 25) (vertices z 12) := by
  have hv := orientation_236_identity z
  have hp : 0 < u2235 z := interval_positive (range2235 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 12)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_237 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 39) (vertices z 26) (vertices z 12) := by
  have hv := orientation_237_identity z
  have hp : 0 < u2239 z := interval_positive (range2239 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 12)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_238 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 25) (vertices z 12) := by
  have hv := orientation_238_identity z
  have hp : 0 < u2245 z := interval_positive (range2245 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_239 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 39) (vertices z 13) (vertices z 26) := by
  have hv := orientation_239_identity z
  have hp : 0 < u2249 z := interval_positive (range2249 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 12)) (toPlane (weightedCenters z 13)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_240 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 39) (vertices z 13) (vertices z 12) := by
  have hv := orientation_240_identity z
  have hp : 0 < u2253 z := interval_positive (range2253 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 12)) (toPlane (weightedCenters z 13)) (toPlane (weightedCenters z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_241 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 13) (vertices z 26) (vertices z 12) := by
  have hv := orientation_241_identity z
  have hp : 0 < u2261 z := interval_positive (range2261 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 13)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_242 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 24) (vertices z 38) := by
  have hv := orientation_242_identity z
  have hp : 0 < u2265 z := interval_positive (range2265 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 24)) (toPlane (weightedAnchors z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_243 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 24) (vertices z 12) := by
  have hv := orientation_243_identity z
  have hp : 0 < u2269 z := interval_positive (range2269 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_244 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 24) (vertices z 38) (vertices z 12) := by
  have hv := orientation_244_identity z
  have hp : 0 < u2276 z := interval_positive (range2276 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 24)) (toPlane (weightedAnchors z 11)) (toPlane (weightedCenters z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_245 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 24) (vertices z 37) (vertices z 38) := by
  have hv := orientation_245_identity z
  have hp : 0 < u2282 z := interval_positive (range2282 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 24)) (toPlane (weightedAnchors z 10)) (toPlane (weightedAnchors z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_246 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 24) (vertices z 37) (vertices z 12) := by
  have hv := orientation_246_identity z
  have hp : 0 < u2286 z := interval_positive (range2286 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 24)) (toPlane (weightedAnchors z 10)) (toPlane (weightedCenters z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_247 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 37) (vertices z 38) (vertices z 12) := by
  have hv := orientation_247_identity z
  have hp : 0 < u2292 z := interval_positive (range2292 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 10)) (toPlane (weightedAnchors z 11)) (toPlane (weightedCenters z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_248 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 12) (vertices z 24) (vertices z 37) := by
  have hv := orientation_248_identity z
  have hp : 0 < u2300 z := interval_positive (range2300 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 12)) (toPlane (weightedCenters z 24)) (toPlane (weightedAnchors z 10))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_249 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 12) (vertices z 24) (vertices z 11) := by
  have hv := orientation_249_identity z
  have hp : 0 < u2306 z := interval_positive (range2306 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 12)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_250 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 24) (vertices z 37) (vertices z 11) := by
  have hv := orientation_250_identity z
  have hp : 0 < u2312 z := interval_positive (range2312 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 24)) (toPlane (weightedAnchors z 10)) (toPlane (weightedCenters z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_251 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 37) (vertices z 12) (vertices z 11) := by
  have hv := orientation_251_identity z
  have hp : 0 < u2318 z := interval_positive (range2318 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 10)) (toPlane (weightedCenters z 12)) (toPlane (weightedCenters z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_252 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 37) (vertices z 38) (vertices z 11) := by
  have hv := orientation_252_identity z
  have hp : 0 < u2322 z := interval_positive (range2322 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 10)) (toPlane (weightedAnchors z 11)) (toPlane (weightedCenters z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_253 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 38) (vertices z 12) (vertices z 11) := by
  have hv := orientation_253_identity z
  have hp : 0 < u2328 z := interval_positive (range2328 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 11)) (toPlane (weightedCenters z 12)) (toPlane (weightedCenters z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_254 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 12) (vertices z 25) (vertices z 24) := by
  have hv := orientation_254_identity z
  have hp : 0 < u2334 z := interval_positive (range2334 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 12)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_255 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 12) (vertices z 25) (vertices z 11) := by
  have hv := orientation_255_identity z
  have hp : 0 < u2338 z := interval_positive (range2338 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 12)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_256 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 24) (vertices z 11) := by
  have hv := orientation_256_identity z
  have hp : 0 < u2344 z := interval_positive (range2344 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_257 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 12) (vertices z 26) (vertices z 25) := by
  have hv := orientation_257_identity z
  have hp : 0 < u2348 z := interval_positive (range2348 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 12)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_258 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 12) (vertices z 26) (vertices z 11) := by
  have hv := orientation_258_identity z
  have hp : 0 < u2352 z := interval_positive (range2352 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 12)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_259 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 26) (vertices z 25) (vertices z 11) := by
  have hv := orientation_259_identity z
  have hp : 0 < u2358 z := interval_positive (range2358 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_260 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 24) (vertices z 36) (vertices z 37) := by
  have hv := orientation_260_identity z
  have hp : 0 < u2364 z := interval_positive (range2364 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 24)) (toPlane (weightedAnchors z 9)) (toPlane (weightedAnchors z 10))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_261 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 24) (vertices z 36) (vertices z 10) := by
  have hv := orientation_261_identity z
  have hp : 0 < u2370 z := interval_positive (range2370 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 24)) (toPlane (weightedAnchors z 9)) (toPlane (weightedCenters z 10))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_262 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 36) (vertices z 37) (vertices z 10) := by
  have hv := orientation_262_identity z
  have hp : 0 < u2376 z := interval_positive (range2376 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 9)) (toPlane (weightedAnchors z 10)) (toPlane (weightedCenters z 10))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_263 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 37) (vertices z 24) (vertices z 10) := by
  have hv := orientation_263_identity z
  have hp : 0 < u2382 z := interval_positive (range2382 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 10)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 10))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_264 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 37) (vertices z 11) (vertices z 24) := by
  have hv := orientation_264_identity z
  have hp : 0 < u2386 z := interval_positive (range2386 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 10)) (toPlane (weightedCenters z 11)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_265 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 37) (vertices z 11) (vertices z 10) := by
  have hv := orientation_265_identity z
  have hp : 0 < u2390 z := interval_positive (range2390 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 10)) (toPlane (weightedCenters z 11)) (toPlane (weightedCenters z 10))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_266 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 11) (vertices z 24) (vertices z 10) := by
  have hv := orientation_266_identity z
  have hp : 0 < u2398 z := interval_positive (range2398 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 11)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 10))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_267 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 11) (vertices z 25) (vertices z 24) := by
  have hv := orientation_267_identity z
  have hp : 0 < u2404 z := interval_positive (range2404 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 11)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_268 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 11) (vertices z 25) (vertices z 10) := by
  have hv := orientation_268_identity z
  have hp : 0 < u2408 z := interval_positive (range2408 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 11)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 10))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_269 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 25) (vertices z 24) (vertices z 10) := by
  have hv := orientation_269_identity z
  have hp : 0 < u2414 z := interval_positive (range2414 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 10))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_270 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 24) (vertices z 35) (vertices z 36) := by
  have hv := orientation_270_identity z
  have hp : 0 < u2420 z := interval_positive (range2420 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 24)) (toPlane (weightedAnchors z 8)) (toPlane (weightedAnchors z 9))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_271 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 24) (vertices z 35) (vertices z 9) := by
  have hv := orientation_271_identity z
  have hp : 0 < u2426 z := interval_positive (range2426 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 24)) (toPlane (weightedAnchors z 8)) (toPlane (weightedCenters z 9))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_272 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 35) (vertices z 36) (vertices z 9) := by
  have hv := orientation_272_identity z
  have hp : 0 < u2432 z := interval_positive (range2432 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 8)) (toPlane (weightedAnchors z 9)) (toPlane (weightedCenters z 9))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_273 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 36) (vertices z 24) (vertices z 9) := by
  have hv := orientation_273_identity z
  have hp : 0 < u2438 z := interval_positive (range2438 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 9)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 9))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_274 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 36) (vertices z 10) (vertices z 24) := by
  have hv := orientation_274_identity z
  have hp : 0 < u2442 z := interval_positive (range2442 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 9)) (toPlane (weightedCenters z 10)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_275 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 36) (vertices z 10) (vertices z 9) := by
  have hv := orientation_275_identity z
  have hp : 0 < u2446 z := interval_positive (range2446 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 9)) (toPlane (weightedCenters z 10)) (toPlane (weightedCenters z 9))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_276 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 10) (vertices z 24) (vertices z 9) := by
  have hv := orientation_276_identity z
  have hp : 0 < u2454 z := interval_positive (range2454 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 10)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 9))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_277 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 24) (vertices z 23) (vertices z 35) := by
  have hv := orientation_277_identity z
  have hp : 0 < u2458 z := interval_positive (range2458 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 23)) (toPlane (weightedAnchors z 8))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_278 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 24) (vertices z 23) (vertices z 9) := by
  have hv := orientation_278_identity z
  have hp : 0 < u2462 z := interval_positive (range2462 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 9))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_279 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 23) (vertices z 35) (vertices z 9) := by
  have hv := orientation_279_identity z
  have hp : 0 < u2468 z := interval_positive (range2468 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 23)) (toPlane (weightedAnchors z 8)) (toPlane (weightedCenters z 9))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_280 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 23) (vertices z 34) (vertices z 35) := by
  have hv := orientation_280_identity z
  have hp : 0 < u2473 z := interval_positive (range2473 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 23)) (toPlane (weightedAnchors z 7)) (toPlane (weightedAnchors z 8))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_281 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 23) (vertices z 34) (vertices z 8) := by
  have hv := orientation_281_identity z
  have hp : 0 < u2479 z := interval_positive (range2479 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 23)) (toPlane (weightedAnchors z 7)) (toPlane (weightedCenters z 8))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_282 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 34) (vertices z 35) (vertices z 8) := by
  have hv := orientation_282_identity z
  have hp : 0 < u2485 z := interval_positive (range2485 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 7)) (toPlane (weightedAnchors z 8)) (toPlane (weightedCenters z 8))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_283 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 35) (vertices z 23) (vertices z 8) := by
  have hv := orientation_283_identity z
  have hp : 0 < u2490 z := interval_positive (range2490 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 8)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 8))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_284 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 35) (vertices z 9) (vertices z 23) := by
  have hv := orientation_284_identity z
  have hp : 0 < u2494 z := interval_positive (range2494 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 8)) (toPlane (weightedCenters z 9)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_285 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 35) (vertices z 9) (vertices z 8) := by
  have hv := orientation_285_identity z
  have hp : 0 < u2498 z := interval_positive (range2498 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 8)) (toPlane (weightedCenters z 9)) (toPlane (weightedCenters z 8))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_286 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 9) (vertices z 23) (vertices z 8) := by
  have hv := orientation_286_identity z
  have hp : 0 < u2505 z := interval_positive (range2505 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 9)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 8))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_287 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 9) (vertices z 24) (vertices z 23) := by
  have hv := orientation_287_identity z
  have hp : 0 < u2510 z := interval_positive (range2510 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 9)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_288 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 9) (vertices z 24) (vertices z 8) := by
  have hv := orientation_288_identity z
  have hp : 0 < u2513 z := interval_positive (range2513 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 9)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 8))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_289 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 24) (vertices z 23) (vertices z 8) := by
  have hv := orientation_289_identity z
  have hp : 0 < u2518 z := interval_positive (range2518 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 8))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_290 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 22) (vertices z 33) (vertices z 34) := by
  have hv := orientation_290_identity z
  have hp : 0 < u2526 z := interval_positive (range2526 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 22)) (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 7))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_291 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 22) (vertices z 33) (vertices z 7) := by
  have hv := orientation_291_identity z
  have hp : 0 < u2532 z := interval_positive (range2532 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 22)) (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 7))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_292 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 34) (vertices z 7) := by
  have hv := orientation_292_identity z
  have hp : 0 < u2537 z := interval_positive (range2537 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 7)) (toPlane (weightedCenters z 7))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_293 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 34) (vertices z 22) (vertices z 7) := by
  have hv := orientation_293_identity z
  have hp : 0 < u2542 z := interval_positive (range2542 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 7)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 7))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_294 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 34) (vertices z 23) (vertices z 7) := by
  have hv := orientation_294_identity z
  have hp : 0 < u2546 z := interval_positive (range2546 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 7)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 7))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_295 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 23) (vertices z 22) (vertices z 7) := by
  have hv := orientation_295_identity z
  have hp : 0 < u2551 z := interval_positive (range2551 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 7))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_296 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 34) (vertices z 8) (vertices z 23) := by
  have hv := orientation_296_identity z
  have hp : 0 < u2555 z := interval_positive (range2555 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 7)) (toPlane (weightedCenters z 8)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_297 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 34) (vertices z 8) (vertices z 7) := by
  have hv := orientation_297_identity z
  have hp : 0 < u2559 z := interval_positive (range2559 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 7)) (toPlane (weightedCenters z 8)) (toPlane (weightedCenters z 7))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_298 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 8) (vertices z 23) (vertices z 7) := by
  have hv := orientation_298_identity z
  have hp : 0 < u2565 z := interval_positive (range2565 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 8)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 7))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_299 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 22) (vertices z 21) (vertices z 33) := by
  have hv := orientation_299_identity z
  have hp : 0 < u2569 z := interval_positive (range2569 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 21)) (toPlane (weightedAnchors z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_300 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 22) (vertices z 21) (vertices z 7) := by
  have hv := orientation_300_identity z
  have hp : 0 < u2573 z := interval_positive (range2573 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 7))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_301 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 33) (vertices z 7) := by
  have hv := orientation_301_identity z
  have hp : 0 < u2580 z := interval_positive (range2580 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 7))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_302 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 32) (vertices z 33) := by
  have hv := orientation_302_identity z
  have hp : 0 < u2585 z := interval_positive (range2585 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_303 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 32) (vertices z 7) := by
  have hv := orientation_303_identity z
  have hp : 0 < u2589 z := interval_positive (range2589 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 7))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_304 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 33) (vertices z 7) := by
  have hv := orientation_304_identity z
  have hp : 0 < u2595 z := interval_positive (range2595 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 7))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_305 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 7) (vertices z 21) (vertices z 32) := by
  have hv := orientation_305_identity z
  have hp : 0 < u2603 z := interval_positive (range2603 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 7)) (toPlane (weightedCenters z 21)) (toPlane (weightedAnchors z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_306 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 7) (vertices z 21) (vertices z 6) := by
  have hv := orientation_306_identity z
  have hp : 0 < u2609 z := interval_positive (range2609 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 7)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_307 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 32) (vertices z 6) := by
  have hv := orientation_307_identity z
  have hp : 0 < u2615 z := interval_positive (range2615 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_308 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 7) (vertices z 6) := by
  have hv := orientation_308_identity z
  have hp : 0 < u2621 z := interval_positive (range2621 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 7)) (toPlane (weightedCenters z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_309 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 33) (vertices z 6) := by
  have hv := orientation_309_identity z
  have hp : 0 < u2625 z := interval_positive (range2625 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_310 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 33) (vertices z 7) (vertices z 6) := by
  have hv := orientation_310_identity z
  have hp : 0 < u2630 z := interval_positive (range2630 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 7)) (toPlane (weightedCenters z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_311 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 7) (vertices z 22) (vertices z 21) := by
  have hv := orientation_311_identity z
  have hp : 0 < u2636 z := interval_positive (range2636 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 7)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_312 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 7) (vertices z 22) (vertices z 6) := by
  have hv := orientation_312_identity z
  have hp : 0 < u2640 z := interval_positive (range2640 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 7)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_313 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 22) (vertices z 21) (vertices z 6) := by
  have hv := orientation_313_identity z
  have hp : 0 < u2646 z := interval_positive (range2646 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_314 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 7) (vertices z 23) (vertices z 22) := by
  have hv := orientation_314_identity z
  have hp : 0 < u2650 z := interval_positive (range2650 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 7)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_315 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 7) (vertices z 23) (vertices z 6) := by
  have hv := orientation_315_identity z
  have hp : 0 < u2654 z := interval_positive (range2654 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 7)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_316 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 23) (vertices z 22) (vertices z 6) := by
  have hv := orientation_316_identity z
  have hp : 0 < u2659 z := interval_positive (range2659 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_317 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 31) (vertices z 32) := by
  have hv := orientation_317_identity z
  have hp : 0 < u2664 z := interval_positive (range2664 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_318 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 31) (vertices z 5) := by
  have hv := orientation_318_identity z
  have hp : 0 < u2669 z := interval_positive (range2669 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_319 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 32) (vertices z 5) := by
  have hv := orientation_319_identity z
  have hp : 0 < u2674 z := interval_positive (range2674 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_320 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 21) (vertices z 5) := by
  have hv := orientation_320_identity z
  have hp : 0 < u2680 z := interval_positive (range2680 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_321 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 6) (vertices z 21) := by
  have hv := orientation_321_identity z
  have hp : 0 < u2684 z := interval_positive (range2684 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 6)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_322 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 32) (vertices z 6) (vertices z 5) := by
  have hv := orientation_322_identity z
  have hp : 0 < u2688 z := interval_positive (range2688 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 6)) (toPlane (weightedCenters z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_323 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 6) (vertices z 21) (vertices z 5) := by
  have hv := orientation_323_identity z
  have hp : 0 < u2696 z := interval_positive (range2696 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 6)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_324 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 6) (vertices z 22) (vertices z 21) := by
  have hv := orientation_324_identity z
  have hp : 0 < u2702 z := interval_positive (range2702 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 6)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_325 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 6) (vertices z 22) (vertices z 5) := by
  have hv := orientation_325_identity z
  have hp : 0 < u2706 z := interval_positive (range2706 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 6)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_326 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 22) (vertices z 21) (vertices z 5) := by
  have hv := orientation_326_identity z
  have hp : 0 < u2712 z := interval_positive (range2712 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_327 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 30) (vertices z 31) := by
  have hv := orientation_327_identity z
  have hp : 0 < u2717 z := interval_positive (range2717 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedAnchors z 3)) (toPlane (weightedAnchors z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_328 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 30) (vertices z 4) := by
  have hv := orientation_328_identity z
  have hp : 0 < u2722 z := interval_positive (range2722 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_329 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 30) (vertices z 31) (vertices z 4) := by
  have hv := orientation_329_identity z
  have hp : 0 < u2727 z := interval_positive (range2727 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 3)) (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_330 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 21) (vertices z 4) := by
  have hv := orientation_330_identity z
  have hp : 0 < u2732 z := interval_positive (range2732 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_331 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 5) (vertices z 21) := by
  have hv := orientation_331_identity z
  have hp : 0 < u2736 z := interval_positive (range2736 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 5)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_332 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 31) (vertices z 5) (vertices z 4) := by
  have hv := orientation_332_identity z
  have hp : 0 < u2740 z := interval_positive (range2740 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 5)) (toPlane (weightedCenters z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_333 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 5) (vertices z 21) (vertices z 4) := by
  have hv := orientation_333_identity z
  have hp : 0 < u2748 z := interval_positive (range2748 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 5)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_334 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 20) (vertices z 30) := by
  have hv := orientation_334_identity z
  have hp : 0 < u2752 z := interval_positive (range2752 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 20)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_335 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 20) (vertices z 4) := by
  have hv := orientation_335_identity z
  have hp : 0 < u2756 z := interval_positive (range2756 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_336 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 20) (vertices z 30) (vertices z 4) := by
  have hv := orientation_336_identity z
  have hp : 0 < u2764 z := interval_positive (range2764 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 20)) (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_337 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 20) (vertices z 29) (vertices z 30) := by
  have hv := orientation_337_identity z
  have hp : 0 < u2770 z := interval_positive (range2770 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 20)) (toPlane (weightedAnchors z 2)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_338 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 20) (vertices z 29) (vertices z 3) := by
  have hv := orientation_338_identity z
  have hp : 0 < u2776 z := interval_positive (range2776 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 20)) (toPlane (weightedAnchors z 2)) (toPlane (weightedCenters z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_339 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 29) (vertices z 30) (vertices z 3) := by
  have hv := orientation_339_identity z
  have hp : 0 < u2782 z := interval_positive (range2782 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 2)) (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_340 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 30) (vertices z 20) (vertices z 3) := by
  have hv := orientation_340_identity z
  have hp : 0 < u2788 z := interval_positive (range2788 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_341 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 30) (vertices z 4) (vertices z 20) := by
  have hv := orientation_341_identity z
  have hp : 0 < u2792 z := interval_positive (range2792 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 4)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_342 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 30) (vertices z 4) (vertices z 3) := by
  have hv := orientation_342_identity z
  have hp : 0 < u2796 z := interval_positive (range2796 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 4)) (toPlane (weightedCenters z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_343 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 4) (vertices z 20) (vertices z 3) := by
  have hv := orientation_343_identity z
  have hp : 0 < u2805 z := interval_positive (range2805 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 4)) (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_344 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 4) (vertices z 21) (vertices z 20) := by
  have hv := orientation_344_identity z
  have hp : 0 < u2810 z := interval_positive (range2810 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 4)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_345 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 4) (vertices z 21) (vertices z 3) := by
  have hv := orientation_345_identity z
  have hp : 0 < u2814 z := interval_positive (range2814 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 4)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_346 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 21) (vertices z 20) (vertices z 3) := by
  have hv := orientation_346_identity z
  have hp : 0 < u2820 z := interval_positive (range2820 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_347 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 19) (vertices z 28) (vertices z 29) := by
  have hv := orientation_347_identity z
  have hp : 0 < u2827 z := interval_positive (range2827 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 19)) (toPlane (weightedAnchors z 1)) (toPlane (weightedAnchors z 2))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_348 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 19) (vertices z 28) (vertices z 2) := by
  have hv := orientation_348_identity z
  have hp : 0 < u2833 z := interval_positive (range2833 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 19)) (toPlane (weightedAnchors z 1)) (toPlane (weightedCenters z 2))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_349 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 28) (vertices z 29) (vertices z 2) := by
  have hv := orientation_349_identity z
  have hp : 0 < u2838 z := interval_positive (range2838 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 1)) (toPlane (weightedAnchors z 2)) (toPlane (weightedCenters z 2))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_350 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 29) (vertices z 19) (vertices z 2) := by
  have hv := orientation_350_identity z
  have hp : 0 < u2843 z := interval_positive (range2843 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 2)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 2))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_351 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 29) (vertices z 20) (vertices z 2) := by
  have hv := orientation_351_identity z
  have hp : 0 < u2847 z := interval_positive (range2847 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 2)) (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 2))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_352 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 20) (vertices z 19) (vertices z 2) := by
  have hv := orientation_352_identity z
  have hp : 0 < u2852 z := interval_positive (range2852 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 2))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_353 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 29) (vertices z 3) (vertices z 20) := by
  have hv := orientation_353_identity z
  have hp : 0 < u2856 z := interval_positive (range2856 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 2)) (toPlane (weightedCenters z 3)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_354 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 29) (vertices z 3) (vertices z 2) := by
  have hv := orientation_354_identity z
  have hp : 0 < u2860 z := interval_positive (range2860 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 2)) (toPlane (weightedCenters z 3)) (toPlane (weightedCenters z 2))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_355 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 3) (vertices z 20) (vertices z 2) := by
  have hv := orientation_355_identity z
  have hp : 0 < u2868 z := interval_positive (range2868 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 3)) (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 2))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_356 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 19) (vertices z 18) (vertices z 28) := by
  have hv := orientation_356_identity z
  have hp : 0 < u2872 z := interval_positive (range2872 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 18)) (toPlane (weightedAnchors z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_357 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 19) (vertices z 18) (vertices z 2) := by
  have hv := orientation_357_identity z
  have hp : 0 < u2876 z := interval_positive (range2876 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 2))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_358 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 18) (vertices z 28) (vertices z 2) := by
  have hv := orientation_358_identity z
  have hp : 0 < u2883 z := interval_positive (range2883 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 18)) (toPlane (weightedAnchors z 1)) (toPlane (weightedCenters z 2))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_359 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 18) (vertices z 27) (vertices z 28) := by
  have hv := orientation_359_identity z
  have hp : 0 < u2888 z := interval_positive (range2888 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 18)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_360 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 18) (vertices z 27) (vertices z 2) := by
  have hv := orientation_360_identity z
  have hp : 0 < u2892 z := interval_positive (range2892 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 18)) (toPlane (weightedAnchors z 0)) (toPlane (weightedCenters z 2))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_361 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 28) (vertices z 2) := by
  have hv := orientation_361_identity z
  have hp : 0 < u2898 z := interval_positive (range2898 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 1)) (toPlane (weightedCenters z 2))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_362 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 2) (vertices z 18) (vertices z 27) := by
  have hv := orientation_362_identity z
  have hp : 0 < u2905 z := interval_positive (range2905 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 2)) (toPlane (weightedCenters z 18)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_363 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 2) (vertices z 18) (vertices z 1) := by
  have hv := orientation_363_identity z
  have hp : 0 < u2911 z := interval_positive (range2911 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 2)) (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_364 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 18) (vertices z 27) (vertices z 1) := by
  have hv := orientation_364_identity z
  have hp : 0 < u2917 z := interval_positive (range2917 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 18)) (toPlane (weightedAnchors z 0)) (toPlane (weightedCenters z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_365 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 2) (vertices z 1) := by
  have hv := orientation_365_identity z
  have hp : 0 < u2923 z := interval_positive (range2923 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedCenters z 2)) (toPlane (weightedCenters z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_366 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 28) (vertices z 1) := by
  have hv := orientation_366_identity z
  have hp : 0 < u2927 z := interval_positive (range2927 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 1)) (toPlane (weightedCenters z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_367 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 28) (vertices z 2) (vertices z 1) := by
  have hv := orientation_367_identity z
  have hp : 0 < u2933 z := interval_positive (range2933 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 1)) (toPlane (weightedCenters z 2)) (toPlane (weightedCenters z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_368 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 2) (vertices z 19) (vertices z 18) := by
  have hv := orientation_368_identity z
  have hp : 0 < u2939 z := interval_positive (range2939 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 2)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 18))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_369 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 2) (vertices z 19) (vertices z 1) := by
  have hv := orientation_369_identity z
  have hp : 0 < u2943 z := interval_positive (range2943 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 2)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_370 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 19) (vertices z 18) (vertices z 1) := by
  have hv := orientation_370_identity z
  have hp : 0 < u2949 z := interval_positive (range2949 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_371 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 2) (vertices z 20) (vertices z 19) := by
  have hv := orientation_371_identity z
  have hp : 0 < u2953 z := interval_positive (range2953 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 2)) (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_372 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 2) (vertices z 20) (vertices z 1) := by
  have hv := orientation_372_identity z
  have hp : 0 < u2956 z := interval_positive (range2956 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 2)) (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_373 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 20) (vertices z 19) (vertices z 1) := by
  have hv := orientation_373_identity z
  have hp : 0 < u2961 z := interval_positive (range2961 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_374 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 18) (vertices z 41) (vertices z 27) := by
  have hv := orientation_374_identity z
  have hp : 0 < u2966 z := interval_positive (range2966 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 18)) (toPlane (weightedAnchors z 14)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_375 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 18) (vertices z 41) (vertices z 0) := by
  have hv := orientation_375_identity z
  have hp : 0 < u2971 z := interval_positive (range2971 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 18)) (toPlane (weightedAnchors z 14)) (toPlane (weightedCenters z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_376 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 41) (vertices z 27) (vertices z 0) := by
  have hv := orientation_376_identity z
  have hp : 0 < u2976 z := interval_positive (range2976 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 14)) (toPlane (weightedAnchors z 0)) (toPlane (weightedCenters z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_377 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 18) (vertices z 0) := by
  have hv := orientation_377_identity z
  have hp : 0 < u2981 z := interval_positive (range2981 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_378 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 1) (vertices z 18) := by
  have hv := orientation_378_identity z
  have hp : 0 < u2985 z := interval_positive (range2985 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedCenters z 1)) (toPlane (weightedCenters z 18))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_379 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 1) (vertices z 0) := by
  have hv := orientation_379_identity z
  have hp : 0 < u2989 z := interval_positive (range2989 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedCenters z 1)) (toPlane (weightedCenters z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_380 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 1) (vertices z 18) (vertices z 0) := by
  have hv := orientation_380_identity z
  have hp : 0 < u2997 z := interval_positive (range2997 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 1)) (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_381 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 18) (vertices z 14) (vertices z 41) := by
  have hv := orientation_381_identity z
  have hp : 0 < u3001 z := interval_positive (range3001 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 14)) (toPlane (weightedAnchors z 14))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_382 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 18) (vertices z 14) (vertices z 0) := by
  have hv := orientation_382_identity z
  have hp : 0 < u3005 z := interval_positive (range3005 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 14)) (toPlane (weightedCenters z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_383 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 14) (vertices z 41) (vertices z 0) := by
  have hv := orientation_383_identity z
  have hp : 0 < u3012 z := interval_positive (range3012 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 14)) (toPlane (weightedAnchors z 14)) (toPlane (weightedCenters z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_384 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 1) (vertices z 19) (vertices z 18) := by
  have hv := orientation_384_identity z
  have hp : 0 < u3017 z := interval_positive (range3017 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 1)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 18))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_385 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 1) (vertices z 19) (vertices z 0) := by
  have hv := orientation_385_identity z
  have hp : 0 < u3021 z := interval_positive (range3021 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 1)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_386 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 19) (vertices z 18) (vertices z 0) := by
  have hv := orientation_386_identity z
  have hp : 0 < u3024 z := interval_positive (range3024 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_387 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 28) (vertices z 29) := by
  have hv := orientation_387_identity z
  have hp : 0 < u3030 z := interval_positive (range3030 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 1)) (toPlane (weightedAnchors z 2))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_388 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 29) (vertices z 30) := by
  have hv := orientation_388_identity z
  have hp : 0 < u3034 z := interval_positive (range3034 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 2)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_389 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 30) (vertices z 31) := by
  have hv := orientation_389_identity z
  have hp : 0 < u3040 z := interval_positive (range3040 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 3)) (toPlane (weightedAnchors z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_390 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 31) (vertices z 32) := by
  have hv := orientation_390_identity z
  have hp : 0 < u3046 z := interval_positive (range3046 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_391 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 32) (vertices z 33) := by
  have hv := orientation_391_identity z
  have hp : 0 < u3052 z := interval_positive (range3052 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_392 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 33) (vertices z 34) := by
  have hv := orientation_392_identity z
  have hp : 0 < u3058 z := interval_positive (range3058 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 7))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_393 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 34) (vertices z 35) := by
  have hv := orientation_393_identity z
  have hp : 0 < u3063 z := interval_positive (range3063 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 7)) (toPlane (weightedAnchors z 8))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_394 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 35) (vertices z 36) := by
  have hv := orientation_394_identity z
  have hp : 0 < u3068 z := interval_positive (range3068 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 8)) (toPlane (weightedAnchors z 9))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_395 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 36) (vertices z 37) := by
  have hv := orientation_395_identity z
  have hp : 0 < u3074 z := interval_positive (range3074 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 9)) (toPlane (weightedAnchors z 10))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_396 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 37) (vertices z 38) := by
  have hv := orientation_396_identity z
  have hp : 0 < u3079 z := interval_positive (range3079 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 10)) (toPlane (weightedAnchors z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_397 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 38) (vertices z 39) := by
  have hv := orientation_397_identity z
  have hp : 0 < u3084 z := interval_positive (range3084 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_398 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 39) (vertices z 40) := by
  have hv := orientation_398_identity z
  have hp : 0 < u3089 z := interval_positive (range3089 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 12)) (toPlane (weightedAnchors z 13))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_399 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 27) (vertices z 40) (vertices z 41) := by
  have hv := orientation_399_identity z
  have hp : 0 < u3094 z := interval_positive (range3094 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 13)) (toPlane (weightedAnchors z 14))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_400 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 0) (vertices z 1) (vertices z 19) := by
  have hv := orientation_400_identity z
  have hp : 0 < u322 z := interval_positive (range322 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 0)) (toPlane (weightedCenters z 1)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_401 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 0) (vertices z 18) (vertices z 14) := by
  have hv := orientation_401_identity z
  have hp : 0 < u3101 z := interval_positive (range3101 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 0)) (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 14))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_402 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 0) (vertices z 19) (vertices z 18) := by
  have hv := orientation_402_identity z
  have hp : 0 < u3105 z := interval_positive (range3105 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 0)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 18))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_403 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 1) (vertices z 2) (vertices z 20) := by
  have hv := orientation_403_identity z
  have hp : 0 < u3111 z := interval_positive (range3111 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 1)) (toPlane (weightedCenters z 2)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_404 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 1) (vertices z 20) (vertices z 19) := by
  have hv := orientation_404_identity z
  have hp : 0 < u3115 z := interval_positive (range3115 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 1)) (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_405 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 2) (vertices z 3) (vertices z 20) := by
  have hv := orientation_405_identity z
  have hp : 0 < u377 z := interval_positive (range377 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 2)) (toPlane (weightedCenters z 3)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_406 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 3) (vertices z 4) (vertices z 21) := by
  have hv := orientation_406_identity z
  have hp : 0 < u411 z := interval_positive (range411 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 3)) (toPlane (weightedCenters z 4)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_407 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 3) (vertices z 21) (vertices z 20) := by
  have hv := orientation_407_identity z
  have hp : 0 < u3119 z := interval_positive (range3119 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 3)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_408 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 4) (vertices z 5) (vertices z 21) := by
  have hv := orientation_408_identity z
  have hp : 0 < u3124 z := interval_positive (range3124 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 4)) (toPlane (weightedCenters z 5)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_409 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 5) (vertices z 6) (vertices z 22) := by
  have hv := orientation_409_identity z
  have hp : 0 < u459 z := interval_positive (range459 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 5)) (toPlane (weightedCenters z 6)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_410 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 5) (vertices z 22) (vertices z 21) := by
  have hv := orientation_410_identity z
  have hp : 0 < u3128 z := interval_positive (range3128 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 5)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_411 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 6) (vertices z 7) (vertices z 23) := by
  have hv := orientation_411_identity z
  have hp : 0 < u3134 z := interval_positive (range3134 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 6)) (toPlane (weightedCenters z 7)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_412 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 6) (vertices z 23) (vertices z 22) := by
  have hv := orientation_412_identity z
  have hp : 0 < u3138 z := interval_positive (range3138 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 6)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_413 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 7) (vertices z 8) (vertices z 23) := by
  have hv := orientation_413_identity z
  have hp : 0 < u509 z := interval_positive (range509 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 7)) (toPlane (weightedCenters z 8)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_414 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 8) (vertices z 9) (vertices z 24) := by
  have hv := orientation_414_identity z
  have hp : 0 < u543 z := interval_positive (range543 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 8)) (toPlane (weightedCenters z 9)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_415 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 8) (vertices z 24) (vertices z 23) := by
  have hv := orientation_415_identity z
  have hp : 0 < u3142 z := interval_positive (range3142 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 8)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_416 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 9) (vertices z 10) (vertices z 24) := by
  have hv := orientation_416_identity z
  have hp : 0 < u3147 z := interval_positive (range3147 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 9)) (toPlane (weightedCenters z 10)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_417 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 10) (vertices z 11) (vertices z 25) := by
  have hv := orientation_417_identity z
  have hp : 0 < u585 z := interval_positive (range585 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 10)) (toPlane (weightedCenters z 11)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_418 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 10) (vertices z 25) (vertices z 24) := by
  have hv := orientation_418_identity z
  have hp : 0 < u3151 z := interval_positive (range3151 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 10)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_419 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 11) (vertices z 12) (vertices z 26) := by
  have hv := orientation_419_identity z
  have hp : 0 < u3157 z := interval_positive (range3157 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 11)) (toPlane (weightedCenters z 12)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_420 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 11) (vertices z 26) (vertices z 25) := by
  have hv := orientation_420_identity z
  have hp : 0 < u3161 z := interval_positive (range3161 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 11)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_421 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 12) (vertices z 13) (vertices z 26) := by
  have hv := orientation_421_identity z
  have hp : 0 < u622 z := interval_positive (range622 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 12)) (toPlane (weightedCenters z 13)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_422 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 13) (vertices z 14) (vertices z 18) := by
  have hv := orientation_422_identity z
  have hp : 0 < u656 z := interval_positive (range656 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 13)) (toPlane (weightedCenters z 14)) (toPlane (weightedCenters z 18))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_423 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 13) (vertices z 18) (vertices z 26) := by
  have hv := orientation_423_identity z
  have hp : 0 < u3165 z := interval_positive (range3165 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 13)) (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_424 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 15) (vertices z 16) (vertices z 17) := by
  have hv := orientation_424_identity z
  have hp : 0 < u693 z := interval_positive (range693 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 15)) (toPlane (weightedCenters z 16)) (toPlane (weightedCenters z 17))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_425 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 15) (vertices z 19) (vertices z 16) := by
  have hv := orientation_425_identity z
  have hp : 0 < u3169 z := interval_positive (range3169 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 15)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 16))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_426 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 15) (vertices z 17) (vertices z 25) := by
  have hv := orientation_426_identity z
  have hp : 0 < u3173 z := interval_positive (range3173 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 15)) (toPlane (weightedCenters z 17)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_427 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 15) (vertices z 18) (vertices z 19) := by
  have hv := orientation_427_identity z
  have hp : 0 < u735 z := interval_positive (range735 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 15)) (toPlane (weightedCenters z 18)) (toPlane (weightedCenters z 19))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_428 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 15) (vertices z 26) (vertices z 18) := by
  have hv := orientation_428_identity z
  have hp : 0 < u3177 z := interval_positive (range3177 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 15)) (toPlane (weightedCenters z 26)) (toPlane (weightedCenters z 18))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_429 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 15) (vertices z 25) (vertices z 26) := by
  have hv := orientation_429_identity z
  have hp : 0 < u775 z := interval_positive (range775 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 15)) (toPlane (weightedCenters z 25)) (toPlane (weightedCenters z 26))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_430 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 16) (vertices z 22) (vertices z 17) := by
  have hv := orientation_430_identity z
  have hp : 0 < u3181 z := interval_positive (range3181 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 16)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 17))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_431 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 16) (vertices z 19) (vertices z 20) := by
  have hv := orientation_431_identity z
  have hp : 0 < u813 z := interval_positive (range813 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 16)) (toPlane (weightedCenters z 19)) (toPlane (weightedCenters z 20))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_432 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 16) (vertices z 20) (vertices z 21) := by
  have hv := orientation_432_identity z
  have hp : 0 < u3185 z := interval_positive (range3185 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 16)) (toPlane (weightedCenters z 20)) (toPlane (weightedCenters z 21))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_433 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 16) (vertices z 21) (vertices z 22) := by
  have hv := orientation_433_identity z
  have hp : 0 < u853 z := interval_positive (range853 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 16)) (toPlane (weightedCenters z 21)) (toPlane (weightedCenters z 22))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_434 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 17) (vertices z 22) (vertices z 23) := by
  have hv := orientation_434_identity z
  have hp : 0 < u887 z := interval_positive (range887 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 17)) (toPlane (weightedCenters z 22)) (toPlane (weightedCenters z 23))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_435 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 17) (vertices z 23) (vertices z 24) := by
  have hv := orientation_435_identity z
  have hp : 0 < u3189 z := interval_positive (range3189 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 17)) (toPlane (weightedCenters z 23)) (toPlane (weightedCenters z 24))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_436 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 17) (vertices z 24) (vertices z 25) := by
  have hv := orientation_436_identity z
  have hp : 0 < u921 z := interval_positive (range921 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 17)) (toPlane (weightedCenters z 24)) (toPlane (weightedCenters z 25))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_437 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 0) (vertices z 27) (vertices z 1) := by
  have hv := orientation_437_identity z
  have hp : 0 < u3195 z := interval_positive (range3195 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 0)) (toPlane (weightedAnchors z 0)) (toPlane (weightedCenters z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_438 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 0) (vertices z 41) (vertices z 27) := by
  have hv := orientation_438_identity z
  have hp : 0 < u3201 z := interval_positive (range3201 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 0)) (toPlane (weightedAnchors z 14)) (toPlane (weightedAnchors z 0))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_439 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 1) (vertices z 28) (vertices z 2) := by
  have hv := orientation_439_identity z
  have hp : 0 < u3206 z := interval_positive (range3206 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 1)) (toPlane (weightedAnchors z 1)) (toPlane (weightedCenters z 2))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_440 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 1) (vertices z 27) (vertices z 28) := by
  have hv := orientation_440_identity z
  have hp : 0 < u3211 z := interval_positive (range3211 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 1)) (toPlane (weightedAnchors z 0)) (toPlane (weightedAnchors z 1))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_441 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 2) (vertices z 29) (vertices z 3) := by
  have hv := orientation_441_identity z
  have hp : 0 < u3217 z := interval_positive (range3217 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 2)) (toPlane (weightedAnchors z 2)) (toPlane (weightedCenters z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_442 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 2) (vertices z 28) (vertices z 29) := by
  have hv := orientation_442_identity z
  have hp : 0 < u3222 z := interval_positive (range3222 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 2)) (toPlane (weightedAnchors z 1)) (toPlane (weightedAnchors z 2))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_443 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 3) (vertices z 30) (vertices z 4) := by
  have hv := orientation_443_identity z
  have hp : 0 < u3228 z := interval_positive (range3228 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 3)) (toPlane (weightedAnchors z 3)) (toPlane (weightedCenters z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_444 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 3) (vertices z 29) (vertices z 30) := by
  have hv := orientation_444_identity z
  have hp : 0 < u3234 z := interval_positive (range3234 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 3)) (toPlane (weightedAnchors z 2)) (toPlane (weightedAnchors z 3))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_445 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 4) (vertices z 31) (vertices z 5) := by
  have hv := orientation_445_identity z
  have hp : 0 < u3240 z := interval_positive (range3240 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 4)) (toPlane (weightedAnchors z 4)) (toPlane (weightedCenters z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_446 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 4) (vertices z 30) (vertices z 31) := by
  have hv := orientation_446_identity z
  have hp : 0 < u3246 z := interval_positive (range3246 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 4)) (toPlane (weightedAnchors z 3)) (toPlane (weightedAnchors z 4))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_447 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 5) (vertices z 32) (vertices z 6) := by
  have hv := orientation_447_identity z
  have hp : 0 < u3252 z := interval_positive (range3252 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 5)) (toPlane (weightedAnchors z 5)) (toPlane (weightedCenters z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_448 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 5) (vertices z 31) (vertices z 32) := by
  have hv := orientation_448_identity z
  have hp : 0 < u3258 z := interval_positive (range3258 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 5)) (toPlane (weightedAnchors z 4)) (toPlane (weightedAnchors z 5))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_449 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 6) (vertices z 33) (vertices z 7) := by
  have hv := orientation_449_identity z
  have hp : 0 < u3264 z := interval_positive (range3264 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 6)) (toPlane (weightedAnchors z 6)) (toPlane (weightedCenters z 7))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_450 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 6) (vertices z 32) (vertices z 33) := by
  have hv := orientation_450_identity z
  have hp : 0 < u3270 z := interval_positive (range3270 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 6)) (toPlane (weightedAnchors z 5)) (toPlane (weightedAnchors z 6))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_451 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 7) (vertices z 34) (vertices z 8) := by
  have hv := orientation_451_identity z
  have hp : 0 < u3276 z := interval_positive (range3276 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 7)) (toPlane (weightedAnchors z 7)) (toPlane (weightedCenters z 8))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_452 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 7) (vertices z 33) (vertices z 34) := by
  have hv := orientation_452_identity z
  have hp : 0 < u3282 z := interval_positive (range3282 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 7)) (toPlane (weightedAnchors z 6)) (toPlane (weightedAnchors z 7))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_453 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 8) (vertices z 35) (vertices z 9) := by
  have hv := orientation_453_identity z
  have hp : 0 < u3288 z := interval_positive (range3288 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 8)) (toPlane (weightedAnchors z 8)) (toPlane (weightedCenters z 9))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_454 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 8) (vertices z 34) (vertices z 35) := by
  have hv := orientation_454_identity z
  have hp : 0 < u3293 z := interval_positive (range3293 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 8)) (toPlane (weightedAnchors z 7)) (toPlane (weightedAnchors z 8))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_455 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 9) (vertices z 36) (vertices z 10) := by
  have hv := orientation_455_identity z
  have hp : 0 < u3298 z := interval_positive (range3298 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 9)) (toPlane (weightedAnchors z 9)) (toPlane (weightedCenters z 10))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_456 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 9) (vertices z 35) (vertices z 36) := by
  have hv := orientation_456_identity z
  have hp : 0 < u3303 z := interval_positive (range3303 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 9)) (toPlane (weightedAnchors z 8)) (toPlane (weightedAnchors z 9))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_457 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 10) (vertices z 37) (vertices z 11) := by
  have hv := orientation_457_identity z
  have hp : 0 < u3309 z := interval_positive (range3309 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 10)) (toPlane (weightedAnchors z 10)) (toPlane (weightedCenters z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_458 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 10) (vertices z 36) (vertices z 37) := by
  have hv := orientation_458_identity z
  have hp : 0 < u3314 z := interval_positive (range3314 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 10)) (toPlane (weightedAnchors z 9)) (toPlane (weightedAnchors z 10))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_459 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 11) (vertices z 38) (vertices z 12) := by
  have hv := orientation_459_identity z
  have hp : 0 < u3319 z := interval_positive (range3319 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 11)) (toPlane (weightedAnchors z 11)) (toPlane (weightedCenters z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_460 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 11) (vertices z 37) (vertices z 38) := by
  have hv := orientation_460_identity z
  have hp : 0 < u3325 z := interval_positive (range3325 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 11)) (toPlane (weightedAnchors z 10)) (toPlane (weightedAnchors z 11))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_461 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 12) (vertices z 39) (vertices z 13) := by
  have hv := orientation_461_identity z
  have hp : 0 < u3330 z := interval_positive (range3330 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 12)) (toPlane (weightedAnchors z 12)) (toPlane (weightedCenters z 13))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_462 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 12) (vertices z 38) (vertices z 39) := by
  have hv := orientation_462_identity z
  have hp : 0 < u3335 z := interval_positive (range3335 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 12)) (toPlane (weightedAnchors z 11)) (toPlane (weightedAnchors z 12))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_463 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 13) (vertices z 40) (vertices z 14) := by
  have hv := orientation_463_identity z
  have hp : 0 < u3341 z := interval_positive (range3341 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 13)) (toPlane (weightedAnchors z 13)) (toPlane (weightedCenters z 14))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_464 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 13) (vertices z 39) (vertices z 40) := by
  have hv := orientation_464_identity z
  have hp : 0 < u3347 z := interval_positive (range3347 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 13)) (toPlane (weightedAnchors z 12)) (toPlane (weightedAnchors z 13))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_465 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 0) (vertices z 14) (vertices z 41) := by
  have hv := orientation_465_identity z
  have hp : 0 < u3351 z := interval_positive (range3351 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 0)) (toPlane (weightedCenters z 14)) (toPlane (weightedAnchors z 14))
  rw [orient_toPlane,← hv]
  exact hh

theorem orientation_466 {z : Root.Vector} (hz : Root.InBox z) :
    0 < orient (vertices z 14) (vertices z 40) (vertices z 41) := by
  have hv := orientation_466_identity z
  have hp : 0 < u3356 z := interval_positive (range3356 z hz) (by decide +kernel)
  have hh := mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) hp
  change 0 < orient (toPlane (weightedCenters z 14)) (toPlane (weightedAnchors z 13)) (toPlane (weightedAnchors z 14))
  rw [orient_toPlane,← hv]
  exact hh

theorem arc_0 {z : Root.Vector} (hz : Root.InBox z) :
    0 < cross (anchorsAt z 0) (anchorsAt z 1) := by
  have hv := arc_0_identity z
  have hp : 0 < u3360 z := interval_positive (range3360 z hz) (by decide +kernel)
  rw [anchorsAt,anchorsAt,cross_toPlane,← hv]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hp

theorem arc_1 {z : Root.Vector} (hz : Root.InBox z) :
    0 < cross (anchorsAt z 1) (anchorsAt z 2) := by
  have hv := arc_1_identity z
  have hp : 0 < u3364 z := interval_positive (range3364 z hz) (by decide +kernel)
  rw [anchorsAt,anchorsAt,cross_toPlane,← hv]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hp

theorem arc_2 {z : Root.Vector} (hz : Root.InBox z) :
    0 < cross (anchorsAt z 2) (anchorsAt z 3) := by
  have hv := arc_2_identity z
  have hp : 0 < u3368 z := interval_positive (range3368 z hz) (by decide +kernel)
  rw [anchorsAt,anchorsAt,cross_toPlane,← hv]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hp

theorem arc_3 {z : Root.Vector} (hz : Root.InBox z) :
    0 < cross (anchorsAt z 3) (anchorsAt z 4) := by
  have hv := arc_3_identity z
  have hp : 0 < u3372 z := interval_positive (range3372 z hz) (by decide +kernel)
  rw [anchorsAt,anchorsAt,cross_toPlane,← hv]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hp

theorem arc_4 {z : Root.Vector} (hz : Root.InBox z) :
    0 < cross (anchorsAt z 4) (anchorsAt z 5) := by
  have hv := arc_4_identity z
  have hp : 0 < u3376 z := interval_positive (range3376 z hz) (by decide +kernel)
  rw [anchorsAt,anchorsAt,cross_toPlane,← hv]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hp

theorem arc_5 {z : Root.Vector} (hz : Root.InBox z) :
    0 < cross (anchorsAt z 5) (anchorsAt z 6) := by
  have hv := arc_5_identity z
  have hp : 0 < u3380 z := interval_positive (range3380 z hz) (by decide +kernel)
  rw [anchorsAt,anchorsAt,cross_toPlane,← hv]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hp

theorem arc_6 {z : Root.Vector} (hz : Root.InBox z) :
    0 < cross (anchorsAt z 6) (anchorsAt z 7) := by
  have hv := arc_6_identity z
  have hp : 0 < u3384 z := interval_positive (range3384 z hz) (by decide +kernel)
  rw [anchorsAt,anchorsAt,cross_toPlane,← hv]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hp

theorem arc_7 {z : Root.Vector} (hz : Root.InBox z) :
    0 < cross (anchorsAt z 7) (anchorsAt z 8) := by
  have hv := arc_7_identity z
  have hp : 0 < u3388 z := interval_positive (range3388 z hz) (by decide +kernel)
  rw [anchorsAt,anchorsAt,cross_toPlane,← hv]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hp

theorem arc_8 {z : Root.Vector} (hz : Root.InBox z) :
    0 < cross (anchorsAt z 8) (anchorsAt z 9) := by
  have hv := arc_8_identity z
  have hp : 0 < u3392 z := interval_positive (range3392 z hz) (by decide +kernel)
  rw [anchorsAt,anchorsAt,cross_toPlane,← hv]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hp

theorem arc_9 {z : Root.Vector} (hz : Root.InBox z) :
    0 < cross (anchorsAt z 9) (anchorsAt z 10) := by
  have hv := arc_9_identity z
  have hp : 0 < u3396 z := interval_positive (range3396 z hz) (by decide +kernel)
  rw [anchorsAt,anchorsAt,cross_toPlane,← hv]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hp

theorem arc_10 {z : Root.Vector} (hz : Root.InBox z) :
    0 < cross (anchorsAt z 10) (anchorsAt z 11) := by
  have hv := arc_10_identity z
  have hp : 0 < u3400 z := interval_positive (range3400 z hz) (by decide +kernel)
  rw [anchorsAt,anchorsAt,cross_toPlane,← hv]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hp

theorem arc_11 {z : Root.Vector} (hz : Root.InBox z) :
    0 < cross (anchorsAt z 11) (anchorsAt z 12) := by
  have hv := arc_11_identity z
  have hp : 0 < u3404 z := interval_positive (range3404 z hz) (by decide +kernel)
  rw [anchorsAt,anchorsAt,cross_toPlane,← hv]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hp

theorem arc_12 {z : Root.Vector} (hz : Root.InBox z) :
    0 < cross (anchorsAt z 12) (anchorsAt z 13) := by
  have hv := arc_12_identity z
  have hp : 0 < u3408 z := interval_positive (range3408 z hz) (by decide +kernel)
  rw [anchorsAt,anchorsAt,cross_toPlane,← hv]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hp

theorem arc_13 {z : Root.Vector} (hz : Root.InBox z) :
    0 < cross (anchorsAt z 13) (anchorsAt z 14) := by
  have hv := arc_13_identity z
  have hp : 0 < u3412 z := interval_positive (range3412 z hz) (by decide +kernel)
  rw [anchorsAt,anchorsAt,cross_toPlane,← hv]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hp

theorem arc_14 {z : Root.Vector} (hz : Root.InBox z) :
    0 < cross (anchorsAt z 14) (anchorsAt z 0) := by
  have hv := arc_14_identity z
  have hp : 0 < u3416 z := interval_positive (range3416 z hz) (by decide +kernel)
  rw [anchorsAt,anchorsAt,cross_toPlane,← hv]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hp

theorem inactive_0_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 0) (weightedCenters z 0) ≤ (z 4)^2 := by
  have hv := inactive_0_0_identity z
  have hp : 0 < u3425 z := interval_positive (range3425 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_0_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 0) (weightedCenters z 1) ≤ (z 4)^2 := by
  have hv := inactive_0_1_identity z
  have hp : 0 < u3431 z := interval_positive (range3431 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_0_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 0) (weightedCenters z 19) ≤ (z 4)^2 := by
  have hv := inactive_0_2_identity z
  have hp : 0 < u3439 z := interval_positive (range3439 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_5_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 5) (weightedCenters z 2) ≤ (z 4)^2 := by
  have hv := inactive_5_0_identity z
  have hp : 0 < u3447 z := interval_positive (range3447 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_5_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 5) (weightedCenters z 3) ≤ (z 4)^2 := by
  have hv := inactive_5_1_identity z
  have hp : 0 < u3455 z := interval_positive (range3455 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_5_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 5) (weightedCenters z 20) ≤ (z 4)^2 := by
  have hv := inactive_5_2_identity z
  have hp : 0 < u3463 z := interval_positive (range3463 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_6_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 6) (weightedCenters z 3) ≤ (z 4)^2 := by
  have hv := inactive_6_0_identity z
  have hp : 0 < u3471 z := interval_positive (range3471 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_6_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 6) (weightedCenters z 4) ≤ (z 4)^2 := by
  have hv := inactive_6_1_identity z
  have hp : 0 < u3479 z := interval_positive (range3479 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_6_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 6) (weightedCenters z 21) ≤ (z 4)^2 := by
  have hv := inactive_6_2_identity z
  have hp : 0 < u3487 z := interval_positive (range3487 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_9_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 9) (weightedCenters z 5) ≤ (z 4)^2 := by
  have hv := inactive_9_0_identity z
  have hp : 0 < u3495 z := interval_positive (range3495 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_9_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 9) (weightedCenters z 6) ≤ (z 4)^2 := by
  have hv := inactive_9_1_identity z
  have hp : 0 < u3503 z := interval_positive (range3503 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_9_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 9) (weightedCenters z 22) ≤ (z 4)^2 := by
  have hv := inactive_9_2_identity z
  have hp : 0 < u3511 z := interval_positive (range3511 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_13_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 13) (weightedCenters z 7) ≤ (z 4)^2 := by
  have hv := inactive_13_0_identity z
  have hp : 0 < u3519 z := interval_positive (range3519 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_13_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 13) (weightedCenters z 8) ≤ (z 4)^2 := by
  have hv := inactive_13_1_identity z
  have hp : 0 < u3527 z := interval_positive (range3527 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_13_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 13) (weightedCenters z 23) ≤ (z 4)^2 := by
  have hv := inactive_13_2_identity z
  have hp : 0 < u3535 z := interval_positive (range3535 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_14_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 14) (weightedCenters z 8) ≤ (z 4)^2 := by
  have hv := inactive_14_0_identity z
  have hp : 0 < u3543 z := interval_positive (range3543 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_14_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 14) (weightedCenters z 9) ≤ (z 4)^2 := by
  have hv := inactive_14_1_identity z
  have hp : 0 < u3551 z := interval_positive (range3551 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_14_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 14) (weightedCenters z 24) ≤ (z 4)^2 := by
  have hv := inactive_14_2_identity z
  have hp : 0 < u3559 z := interval_positive (range3559 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_17_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 17) (weightedCenters z 10) ≤ (z 4)^2 := by
  have hv := inactive_17_0_identity z
  have hp : 0 < u3567 z := interval_positive (range3567 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_17_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 17) (weightedCenters z 11) ≤ (z 4)^2 := by
  have hv := inactive_17_1_identity z
  have hp : 0 < u3575 z := interval_positive (range3575 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_17_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 17) (weightedCenters z 25) ≤ (z 4)^2 := by
  have hv := inactive_17_2_identity z
  have hp : 0 < u3583 z := interval_positive (range3583 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_21_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 21) (weightedCenters z 12) ≤ (z 4)^2 := by
  have hv := inactive_21_0_identity z
  have hp : 0 < u3591 z := interval_positive (range3591 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_21_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 21) (weightedCenters z 13) ≤ (z 4)^2 := by
  have hv := inactive_21_1_identity z
  have hp : 0 < u3599 z := interval_positive (range3599 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_21_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 21) (weightedCenters z 26) ≤ (z 4)^2 := by
  have hv := inactive_21_2_identity z
  have hp : 0 < u3607 z := interval_positive (range3607 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_22_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 22) (weightedCenters z 13) ≤ (z 4)^2 := by
  have hv := inactive_22_0_identity z
  have hp : 0 < u3615 z := interval_positive (range3615 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_22_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 22) (weightedCenters z 14) ≤ (z 4)^2 := by
  have hv := inactive_22_1_identity z
  have hp : 0 < u3623 z := interval_positive (range3623 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_22_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 22) (weightedCenters z 18) ≤ (z 4)^2 := by
  have hv := inactive_22_2_identity z
  have hp : 0 < u3631 z := interval_positive (range3631 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_24_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 24) (weightedCenters z 15) ≤ (z 4)^2 := by
  have hv := inactive_24_0_identity z
  have hp : 0 < u3639 z := interval_positive (range3639 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_24_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 24) (weightedCenters z 16) ≤ (z 4)^2 := by
  have hv := inactive_24_1_identity z
  have hp : 0 < u3647 z := interval_positive (range3647 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_24_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 24) (weightedCenters z 17) ≤ (z 4)^2 := by
  have hv := inactive_24_2_identity z
  have hp : 0 < u3655 z := interval_positive (range3655 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_27_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 27) (weightedCenters z 15) ≤ (z 4)^2 := by
  have hv := inactive_27_0_identity z
  have hp : 0 < u3663 z := interval_positive (range3663 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_27_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 27) (weightedCenters z 18) ≤ (z 4)^2 := by
  have hv := inactive_27_1_identity z
  have hp : 0 < u3671 z := interval_positive (range3671 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_27_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 27) (weightedCenters z 19) ≤ (z 4)^2 := by
  have hv := inactive_27_2_identity z
  have hp : 0 < u3679 z := interval_positive (range3679 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_29_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 29) (weightedCenters z 15) ≤ (z 4)^2 := by
  have hv := inactive_29_0_identity z
  have hp : 0 < u3687 z := interval_positive (range3687 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_29_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 29) (weightedCenters z 25) ≤ (z 4)^2 := by
  have hv := inactive_29_1_identity z
  have hp : 0 < u3695 z := interval_positive (range3695 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_29_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 29) (weightedCenters z 26) ≤ (z 4)^2 := by
  have hv := inactive_29_2_identity z
  have hp : 0 < u3703 z := interval_positive (range3703 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_31_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 31) (weightedCenters z 16) ≤ (z 4)^2 := by
  have hv := inactive_31_0_identity z
  have hp : 0 < u3711 z := interval_positive (range3711 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_31_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 31) (weightedCenters z 19) ≤ (z 4)^2 := by
  have hv := inactive_31_1_identity z
  have hp : 0 < u3719 z := interval_positive (range3719 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_31_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 31) (weightedCenters z 20) ≤ (z 4)^2 := by
  have hv := inactive_31_2_identity z
  have hp : 0 < u3727 z := interval_positive (range3727 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_33_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 33) (weightedCenters z 16) ≤ (z 4)^2 := by
  have hv := inactive_33_0_identity z
  have hp : 0 < u3735 z := interval_positive (range3735 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_33_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 33) (weightedCenters z 21) ≤ (z 4)^2 := by
  have hv := inactive_33_1_identity z
  have hp : 0 < u3743 z := interval_positive (range3743 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_33_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 33) (weightedCenters z 22) ≤ (z 4)^2 := by
  have hv := inactive_33_2_identity z
  have hp : 0 < u3751 z := interval_positive (range3751 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_34_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 34) (weightedCenters z 17) ≤ (z 4)^2 := by
  have hv := inactive_34_0_identity z
  have hp : 0 < u3759 z := interval_positive (range3759 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_34_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 34) (weightedCenters z 22) ≤ (z 4)^2 := by
  have hv := inactive_34_1_identity z
  have hp : 0 < u3767 z := interval_positive (range3767 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_34_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 34) (weightedCenters z 23) ≤ (z 4)^2 := by
  have hv := inactive_34_2_identity z
  have hp : 0 < u3775 z := interval_positive (range3775 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_36_0 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 36) (weightedCenters z 17) ≤ (z 4)^2 := by
  have hv := inactive_36_0_identity z
  have hp : 0 < u3783 z := interval_positive (range3783 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_36_1 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 36) (weightedCenters z 24) ≤ (z 4)^2 := by
  have hv := inactive_36_1_identity z
  have hp : 0 < u3791 z := interval_positive (range3791 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

theorem inactive_36_2 {z : Root.Vector} (hz : Root.InBox z) :
    weightedDist (weightedWitnesses z 36) (weightedCenters z 25) ≤ (z 4)^2 := by
  have hv := inactive_36_2_identity z
  have hp : 0 < u3799 z := interval_positive (range3799 z hz) (by decide +kernel)
  rw [hv] at hp
  linarith

end

end DiskCovering.N27.Upper.Circuit
