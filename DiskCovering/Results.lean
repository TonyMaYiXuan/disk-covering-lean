module

public import DiskCovering.N1
public import DiskCovering.N2
public import DiskCovering.N3
public import DiskCovering.N4
public import DiskCovering.N5
public import DiskCovering.N6
public import DiskCovering.N7
public import DiskCovering.N8
public import DiskCovering.N9
public import DiskCovering.N10
public import DiskCovering.N11
public import DiskCovering.N12
public import DiskCovering.N13
public import DiskCovering.N14
public import DiskCovering.N15
public import DiskCovering.N16
public import DiskCovering.N17
public import DiskCovering.N18
public import DiskCovering.N19
public import DiskCovering.N20
public import DiskCovering.N21
public import DiskCovering.N22
public import DiskCovering.N23
public import DiskCovering.N24
public import DiskCovering.N25
public import DiskCovering.N26
public import DiskCovering.N27
public import DiskCovering.N28
public import DiskCovering.N29
public import DiskCovering.N30

/-!
# Registered optimal radii and attaining covers

Every registered case exports three uniform theorems directly for `optimalRadius`: a
closed numerical enclosure (`optimalRadius_<n>_bounds`, exact for rational radii and
20-decimal-place 1-ULP otherwise), equality with the constructed radius
(`optimalRadius_<n>_attained`), and attainment by the constructed centers `N<n>.centers`
(`covers_<n>_optimal`). Cases with an elementary closed form additionally export
`optimalRadius_<n>_value`. Each case facade exports the identical `radius_bounds` interval.
-/

namespace DiskCovering

/-! ### 1 disk -/

public theorem optimalRadius_1_value : optimalRadius 1 = 1 :=
  N1.optimalRadius_1.trans N1.radius_eq

public theorem optimalRadius_1_bounds :
    1 ≤ optimalRadius 1 ∧
      optimalRadius 1 ≤ 1 :=
  N1.optimalRadius_1 ▸ N1.radius_bounds

public theorem optimalRadius_1_attained : optimalRadius 1 = N1.radius :=
  N1.optimalRadius_1

public theorem covers_1_optimal : covers 1 N1.centers N1.radius :=
  N1.covers_optimal

/-! ### 2 disks -/

public theorem optimalRadius_2_value : optimalRadius 2 = 1 :=
  N2.optimalRadius_2.trans N2.radius_eq

public theorem optimalRadius_2_bounds :
    1 ≤ optimalRadius 2 ∧
      optimalRadius 2 ≤ 1 :=
  N2.optimalRadius_2 ▸ N2.radius_bounds

public theorem optimalRadius_2_attained : optimalRadius 2 = N2.radius :=
  N2.optimalRadius_2

public theorem covers_2_optimal : covers 2 N2.centers N2.radius :=
  N2.covers_optimal

/-! ### 3 disks -/

public theorem optimalRadius_3_value : optimalRadius 3 = Real.sqrt 3 / 2 :=
  N3.optimalRadius_3.trans N3.radius_eq

public theorem optimalRadius_3_bounds :
    0.86602540378443864676 ≤ optimalRadius 3 ∧
      optimalRadius 3 ≤ 0.86602540378443864677 :=
  N3.optimalRadius_3 ▸ N3.radius_bounds

public theorem optimalRadius_3_attained : optimalRadius 3 = N3.radius :=
  N3.optimalRadius_3

public theorem covers_3_optimal : covers 3 N3.centers N3.radius :=
  N3.covers_optimal

/-! ### 4 disks -/

public theorem optimalRadius_4_value : optimalRadius 4 = 1 / Real.sqrt 2 :=
  N4.optimalRadius_4.trans N4.radius_eq

public theorem optimalRadius_4_bounds :
    0.70710678118654752440 ≤ optimalRadius 4 ∧
      optimalRadius 4 ≤ 0.70710678118654752441 :=
  N4.optimalRadius_4 ▸ N4.radius_bounds

public theorem optimalRadius_4_attained : optimalRadius 4 = N4.radius :=
  N4.optimalRadius_4

public theorem covers_4_optimal : covers 4 N4.centers N4.radius :=
  N4.covers_optimal

/-! ### 5 disks -/

public theorem optimalRadius_5_bounds :
    0.60938286408070965467 ≤ optimalRadius 5 ∧
      optimalRadius 5 ≤ 0.60938286408070965468 :=
  N5.optimalRadius_5 ▸ N5.radius_bounds

public theorem optimalRadius_5_attained : optimalRadius 5 = N5.radius :=
  N5.optimalRadius_5

public theorem covers_5_optimal : covers 5 N5.centers N5.radius :=
  N5.covers_optimal

/-! ### 6 disks -/

public theorem optimalRadius_6_bounds :
    0.55590521141658870482 ≤ optimalRadius 6 ∧
      optimalRadius 6 ≤ 0.55590521141658870483 :=
  N6.optimalRadius_6 ▸ N6.radius_bounds

public theorem optimalRadius_6_attained : optimalRadius 6 = N6.radius :=
  N6.optimalRadius_6

public theorem covers_6_optimal : covers 6 N6.centers N6.radius :=
  N6.covers_optimal

/-! ### 7 disks -/

public theorem optimalRadius_7_value : optimalRadius 7 = 1 / 2 :=
  N7.optimalRadius_7.trans N7.radius_eq

public theorem optimalRadius_7_bounds :
    0.5 ≤ optimalRadius 7 ∧
      optimalRadius 7 ≤ 0.5 :=
  N7.optimalRadius_7 ▸ N7.radius_bounds

public theorem optimalRadius_7_attained : optimalRadius 7 = N7.radius :=
  N7.optimalRadius_7

public theorem covers_7_optimal : covers 7 N7.centers N7.radius :=
  N7.covers_optimal

/-! ### 8 disks -/

public theorem optimalRadius_8_value : optimalRadius 8 = 1 / (1 + 2 * Real.cos (2 * Real.pi / 7)) :=
  N8.optimalRadius_8.trans N8.radius_eq

public theorem optimalRadius_8_bounds :
    0.44504186791262880857 ≤ optimalRadius 8 ∧
      optimalRadius 8 ≤ 0.44504186791262880858 :=
  N8.optimalRadius_8 ▸ N8.radius_bounds

public theorem optimalRadius_8_attained : optimalRadius 8 = N8.radius :=
  N8.optimalRadius_8

public theorem covers_8_optimal : covers 8 N8.centers N8.radius :=
  N8.covers_optimal

/-! ### 9 disks -/

public theorem optimalRadius_9_value : optimalRadius 9 = Real.sqrt 2 - 1 :=
  N9.optimalRadius_9.trans N9.radius_eq

public theorem optimalRadius_9_bounds :
    0.41421356237309504880 ≤ optimalRadius 9 ∧
      optimalRadius 9 ≤ 0.41421356237309504881 :=
  N9.optimalRadius_9 ▸ N9.radius_bounds

public theorem optimalRadius_9_attained : optimalRadius 9 = N9.radius :=
  N9.optimalRadius_9

public theorem covers_9_optimal : covers 9 N9.centers N9.radius :=
  N9.covers_optimal

/-! ### 10 disks -/

public theorem optimalRadius_10_value : optimalRadius 10 = 1 / (1 + 2 * Real.cos (2 * Real.pi / 9)) :=
  N10.optimalRadius_10.trans N10.radius_eq

public theorem optimalRadius_10_bounds :
    0.39493084363469845756 ≤ optimalRadius 10 ∧
      optimalRadius 10 ≤ 0.39493084363469845757 :=
  N10.optimalRadius_10 ▸ N10.radius_bounds

public theorem optimalRadius_10_attained : optimalRadius 10 = N10.radius :=
  N10.optimalRadius_10

public theorem covers_10_optimal : covers 10 N10.centers N10.radius :=
  N10.covers_optimal

/-! ### 11 disks -/

public theorem optimalRadius_11_bounds :
    0.37998385311983868972 ≤ optimalRadius 11 ∧
      optimalRadius 11 ≤ 0.37998385311983868973 :=
  N11.optimalRadius_11 ▸ N11.radius_bounds

public theorem optimalRadius_11_attained : optimalRadius 11 = N11.radius :=
  N11.optimalRadius_11

public theorem covers_11_optimal : covers 11 N11.centers N11.radius :=
  N11.covers_optimal

/-! ### 12 disks -/

public theorem optimalRadius_12_bounds :
    0.36110296374450864411 ≤ optimalRadius 12 ∧
      optimalRadius 12 ≤ 0.36110296374450864412 :=
  N12.optimalRadius_12 ▸ N12.radius_bounds

public theorem optimalRadius_12_attained : optimalRadius 12 = N12.radius :=
  N12.optimalRadius_12

public theorem covers_12_optimal : covers 12 N12.centers N12.radius :=
  N12.covers_optimal

/-! ### 13 disks -/

public theorem optimalRadius_13_bounds :
    0.34664545692738964346 ≤ optimalRadius 13 ∧
      optimalRadius 13 ≤ 0.34664545692738964347 :=
  N13.optimalRadius_13 ▸ N13.radius_bounds

public theorem optimalRadius_13_attained : optimalRadius 13 = N13.radius :=
  N13.optimalRadius_13

public theorem covers_13_optimal : covers 13 N13.centers N13.radius :=
  N13.covers_optimal

/-! ### 14 disks -/

public theorem optimalRadius_14_bounds :
    0.33173203427623412255 ≤ optimalRadius 14 ∧
      optimalRadius 14 ≤ 0.33173203427623412256 :=
  N14.optimalRadius_14 ▸ N14.radius_bounds

public theorem optimalRadius_14_attained : optimalRadius 14 = N14.radius :=
  N14.optimalRadius_14

public theorem covers_14_optimal : covers 14 N14.centers N14.radius :=
  N14.covers_optimal

/-! ### 15 disks -/

public theorem optimalRadius_15_bounds :
    0.31814293085926283635 ≤ optimalRadius 15 ∧
      optimalRadius 15 ≤ 0.31814293085926283636 :=
  N15.optimalRadius_15 ▸ N15.radius_bounds

public theorem optimalRadius_15_attained : optimalRadius 15 = N15.radius :=
  N15.optimalRadius_15

public theorem covers_15_optimal : covers 15 N15.centers N15.radius :=
  N15.covers_optimal

/-! ### 16 disks -/

public theorem optimalRadius_16_bounds :
    0.30821980189861784887 ≤ optimalRadius 16 ∧
      optimalRadius 16 ≤ 0.30821980189861784888 :=
  N16.optimalRadius_16 ▸ N16.radius_bounds

public theorem optimalRadius_16_attained : optimalRadius 16 = N16.radius :=
  N16.optimalRadius_16

public theorem covers_16_optimal : covers 16 N16.centers N16.radius :=
  N16.covers_optimal

/-! ### 17 disks -/

public theorem optimalRadius_17_bounds :
    0.29853158925642805986 ≤ optimalRadius 17 ∧
      optimalRadius 17 ≤ 0.29853158925642805987 :=
  N17.optimalRadius_17 ▸ N17.radius_bounds

public theorem optimalRadius_17_attained : optimalRadius 17 = N17.radius :=
  N17.optimalRadius_17

public theorem covers_17_optimal : covers 17 N17.centers N17.radius :=
  N17.covers_optimal

/-! ### 18 disks -/

public theorem optimalRadius_18_bounds :
    0.29016771764056672911 ≤ optimalRadius 18 ∧
      optimalRadius 18 ≤ 0.29016771764056672912 :=
  N18.optimalRadius_18 ▸ N18.radius_bounds

public theorem optimalRadius_18_attained : optimalRadius 18 = N18.radius :=
  N18.optimalRadius_18

public theorem covers_18_optimal : covers 18 N18.centers N18.radius :=
  N18.covers_optimal

/-! ### 19 disks -/

public theorem optimalRadius_19_value : optimalRadius 19 = 1 / Real.sqrt 13 :=
  N19.optimalRadius_19.trans N19.radius_eq

public theorem optimalRadius_19_bounds :
    0.27735009811261456100 ≤ optimalRadius 19 ∧
      optimalRadius 19 ≤ 0.27735009811261456101 :=
  N19.optimalRadius_19 ▸ N19.radius_bounds

public theorem optimalRadius_19_attained : optimalRadius 19 = N19.radius :=
  N19.optimalRadius_19

public theorem covers_19_optimal : covers 19 N19.centers N19.radius :=
  N19.covers_optimal

/-! ### 20 disks -/

public theorem optimalRadius_20_bounds :
    0.27084817843997736519 ≤ optimalRadius 20 ∧
      optimalRadius 20 ≤ 0.27084817843997736520 :=
  N20.optimalRadius_20 ▸ N20.radius_bounds

public theorem optimalRadius_20_attained : optimalRadius 20 = N20.radius :=
  N20.optimalRadius_20

public theorem covers_20_optimal : covers 20 N20.centers N20.radius :=
  N20.covers_optimal

/-! ### 21 disks -/

public theorem optimalRadius_21_bounds :
    0.26284507240358458065 ≤ optimalRadius 21 ∧
      optimalRadius 21 ≤ 0.26284507240358458066 :=
  N21.optimalRadius_21 ▸ N21.radius_bounds

public theorem optimalRadius_21_attained : optimalRadius 21 = N21.radius :=
  N21.optimalRadius_21

public theorem covers_21_optimal : covers 21 N21.centers N21.radius :=
  N21.covers_optimal

/-! ### 22 disks -/

public theorem optimalRadius_22_value : optimalRadius 22 =
    1 / Real.sqrt (32 * Real.cos (Real.pi / 7) ^ 4 - 8 * Real.cos (Real.pi / 7) ^ 2 + 1) :=
  N22.optimalRadius_22.trans N22.radius_eq

public theorem optimalRadius_22_bounds :
    0.25325145983509235807 ≤ optimalRadius 22 ∧
      optimalRadius 22 ≤ 0.25325145983509235808 :=
  N22.optimalRadius_22 ▸ N22.radius_bounds

public theorem optimalRadius_22_attained : optimalRadius 22 = N22.radius :=
  N22.optimalRadius_22

public theorem covers_22_optimal : covers 22 N22.centers N22.radius :=
  N22.covers_optimal

/-! ### 23 disks -/

public theorem optimalRadius_23_bounds :
    0.24995377658605018325 ≤ optimalRadius 23 ∧
      optimalRadius 23 ≤ 0.24995377658605018326 :=
  N23.optimalRadius_23 ▸ N23.radius_bounds

public theorem optimalRadius_23_attained : optimalRadius 23 = N23.radius :=
  N23.optimalRadius_23

public theorem covers_23_optimal : covers 23 N23.centers N23.radius :=
  N23.covers_optimal

/-! ### 24 disks -/

public theorem optimalRadius_24_bounds :
    0.24530165016852390995 ≤ optimalRadius 24 ∧
      optimalRadius 24 ≤ 0.24530165016852390996 :=
  N24.optimalRadius_24 ▸ N24.radius_bounds

public theorem optimalRadius_24_attained : optimalRadius 24 = N24.radius :=
  N24.optimalRadius_24

public theorem covers_24_optimal : covers 24 N24.centers N24.radius :=
  N24.covers_optimal

/-! ### 25 disks -/

public theorem optimalRadius_25_value : optimalRadius 25 = 1 / Real.sqrt (9 + 6 * Real.sqrt 2) :=
  N25.optimalRadius_25.trans N25.radius_eq

public theorem optimalRadius_25_bounds :
    0.23914631173810026822 ≤ optimalRadius 25 ∧
      optimalRadius 25 ≤ 0.23914631173810026823 :=
  N25.optimalRadius_25 ▸ N25.radius_bounds

public theorem optimalRadius_25_attained : optimalRadius 25 = N25.radius :=
  N25.optimalRadius_25

public theorem covers_25_optimal : covers 25 N25.centers N25.radius :=
  N25.covers_optimal

/-! ### 26 disks -/

public theorem optimalRadius_26_bounds :
    0.23470009040044823961 ≤ optimalRadius 26 ∧
      optimalRadius 26 ≤ 0.23470009040044823962 :=
  N26.optimalRadius_26 ▸ N26.radius_bounds

public theorem optimalRadius_26_attained : optimalRadius 26 = N26.radius :=
  N26.optimalRadius_26

public theorem covers_26_optimal : covers 26 N26.centers N26.radius :=
  N26.covers_optimal

/-! ### 27 disks -/

public theorem optimalRadius_27_bounds :
    0.23079558957419143670 ≤ optimalRadius 27 ∧
      optimalRadius 27 ≤ 0.23079558957419143671 :=
  N27.optimalRadius_27 ▸ N27.radius_bounds

public theorem optimalRadius_27_attained : optimalRadius 27 = N27.radius :=
  N27.optimalRadius_27

public theorem covers_27_optimal : covers 27 N27.centers N27.radius :=
  N27.covers_optimal

/-! ### 28 disks -/

public theorem optimalRadius_28_bounds :
    0.22572499119034885346 ≤ optimalRadius 28 ∧
      optimalRadius 28 ≤ 0.22572499119034885347 :=
  N28.optimalRadius_28 ▸ N28.radius_bounds

public theorem optimalRadius_28_attained : optimalRadius 28 = N28.radius :=
  N28.optimalRadius_28

public theorem covers_28_optimal : covers 28 N28.centers N28.radius :=
  N28.covers_optimal

/-! ### 29 disks -/

public theorem optimalRadius_29_bounds :
    0.22166769535578411439 ≤ optimalRadius 29 ∧
      optimalRadius 29 ≤ 0.22166769535578411440 :=
  N29.optimalRadius_29 ▸ N29.radius_bounds

public theorem optimalRadius_29_attained : optimalRadius 29 = N29.radius :=
  N29.optimalRadius_29

public theorem covers_29_optimal : covers 29 N29.centers N29.radius :=
  N29.covers_optimal

/-! ### 30 disks -/

public theorem optimalRadius_30_bounds :
    0.21803943134179367854 ≤ optimalRadius 30 ∧
      optimalRadius 30 ≤ 0.21803943134179367855 :=
  N30.optimalRadius_30 ▸ N30.radius_bounds

public theorem optimalRadius_30_attained : optimalRadius 30 = N30.radius :=
  N30.optimalRadius_30

public theorem covers_30_optimal : covers 30 N30.centers N30.radius :=
  N30.covers_optimal

end DiskCovering
