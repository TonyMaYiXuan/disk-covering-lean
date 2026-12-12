module

public import DiskCovering.N29.Lower.B17.K11.Actual
meta import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain (chartBranch scheduled)

theorem c0 :
    (chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, false, false, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, true, false, false, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, true, true, false, false] &&
   (chartBranch scheduled .shell true false [false, false, false, false, true, false, false, false, true, true, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, true, false, true, false, false, false, false] &&
   (chartBranch scheduled .shell true false [true, true, false, true, true, false] &&
   chartBranch scheduled .shell true false [false, true, false, true, true, true, false, false, false, false, true])))))) = true := by
  native_decide

theorem t0 : chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, false, false, true] = true :=
  (Bool.and_eq_true_iff.mp c0).1
theorem t1 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, true, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c0).2).1
theorem t2 : chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, true, true, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c0).2).2).1
theorem t3 : chartBranch scheduled .shell true false [false, false, false, false, true, false, false, false, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c0).2).2).2).1
theorem t4 : chartBranch scheduled .shell true false [false, true, false, true, true, true, false, true, false, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c0).2).2).2).2).1
theorem t5 : chartBranch scheduled .shell true false [true, true, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c0).2).2).2).2).2).1
theorem t6 : chartBranch scheduled .shell true false [false, true, false, true, true, true, false, false, false, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c0).2).2).2).2).2).2

theorem c1 :
    (chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, true, false, false, true, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, false, true, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, true, false, false, false, false, false, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, true, true, false, false, false, false, false, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, true, true, true, false, true, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, true, true, false, false] &&
   (chartBranch scheduled .shell true false [false, false, false, false, false] &&
   (chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, true, true, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, true, true, false] &&
   (chartBranch scheduled .shell true false [true, true, false, true, false, true, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, true, true, true, true, true, false, false, true, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, true, false, false, false, false, false, false] &&
   (chartBranch scheduled .shell true false [true, true, false, true, false, false, true, true, false, false, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, true, true, false, false, false, true, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, true, true, true, false, false, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, false, true, false, false, true, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, false, true] &&
   (chartBranch scheduled .shell true false [true, false, false, true, true, true] &&
   (chartBranch scheduled .shell true false [true, false, true] &&
   chartBranch scheduled .shell true false [true, true, false, false, true, true, true, true, true, false, true]))))))))))))))))))) = true := by
  native_decide

theorem t7 : chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, true, false, false, true, true] = true :=
  (Bool.and_eq_true_iff.mp c1).1
theorem t8 : chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, false, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).1
theorem t9 : chartBranch scheduled .shell true false [true, true, false, false, false, true, false, false, false, false, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).1
theorem t10 : chartBranch scheduled .shell true false [true, true, false, false, true, true, false, false, false, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).1
theorem t11 : chartBranch scheduled .shell true false [true, true, false, false, true, true, true, false, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).1
theorem t12 : chartBranch scheduled .shell true false [false, true, false, true, false, false, true, true, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).2).1
theorem t13 : chartBranch scheduled .shell true false [false, false, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).2).2).1
theorem t14 : chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).2).2).2).1
theorem t15 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).2).2).2).2).1
theorem t16 : chartBranch scheduled .shell true false [true, true, false, true, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).2).2).2).2).2).1
theorem t17 : chartBranch scheduled .shell true false [true, true, false, false, true, true, true, true, true, false, false, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).2).2).2).2).2).2).1
theorem t18 : chartBranch scheduled .shell true false [false, true, false, true, true, true, false, false, false, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).2).2).2).2).2).2).2).1
theorem t19 : chartBranch scheduled .shell true false [true, true, false, true, false, false, true, true, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem t20 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, true, false, false, false, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem t21 : chartBranch scheduled .shell true false [true, true, false, false, true, true, true, false, false, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem t22 : chartBranch scheduled .shell true false [false, true, false, false, true, false, false, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem t23 : chartBranch scheduled .shell true false [true, true, false, false, false, false, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem t24 : chartBranch scheduled .shell true false [true, false, false, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem t25 : chartBranch scheduled .shell true false [true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem t26 : chartBranch scheduled .shell true false [true, true, false, false, true, true, true, true, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2

theorem c2 :
    (chartBranch scheduled .shell true false [false, true, false, true, true, true, false, true, false, false, false, true, false, true, false, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, true, true, false, true, true, true, true, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, true, false, false, false, false, true, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, false, true, true, false, true, true, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false] &&
   (chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, true] &&
   (chartBranch scheduled .shell true false [false, false, false, false, true, false, false, false, true, true, false, false, true, false, true, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, true, false, false, false, true, false, false, false, true, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, false, true, false, true, false, true, false, false] &&
   (chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, true, true, true, false, false, true, false, true] &&
   (chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, false, true, false, true, true, true, false, true] &&
   chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, false, true, true, true, false, true, true, false]))))))))))) = true := by
  native_decide

theorem t27 : chartBranch scheduled .shell true false [false, true, false, true, true, true, false, true, false, false, false, true, false, true, false, false] = true :=
  (Bool.and_eq_true_iff.mp c2).1
theorem t28 : chartBranch scheduled .shell true false [false, true, false, true, false, false, true, true, false, true, true, true, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c2).2).1
theorem t29 : chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, true, false, false, false, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c2).2).2).1
theorem t30 : chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, false, true, true, false, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c2).2).2).2).1
theorem t31 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c2).2).2).2).2).1
theorem t32 : chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c2).2).2).2).2).2).1
theorem t33 : chartBranch scheduled .shell true false [false, false, false, false, true, false, false, false, true, true, false, false, true, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c2).2).2).2).2).2).2).1
theorem t34 : chartBranch scheduled .shell true false [true, true, false, false, false, true, false, false, false, true, false, false, false, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c2).2).2).2).2).2).2).2).1
theorem t35 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, false, true, false, true, false, true, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c2).2).2).2).2).2).2).2).2).1
theorem t36 : chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, true, true, true, false, false, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c2).2).2).2).2).2).2).2).2).2).1
theorem t37 : chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, false, true, false, true, true, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c2).2).2).2).2).2).2).2).2).2).2).1
theorem t38 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, false, true, true, true, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c2).2).2).2).2).2).2).2).2).2).2).2

theorem c3 :
    (chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, true, true, false, true, true, true, false] &&
   (chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, true, true, true, false, true, true, true, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, true, true, true, true, true, false, true, false, false, false, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, true, true, false, false, true, true, false, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, false, false, false, false, false, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, false, true, false, true, false, true, false, true, false, false, true, false, true, true] &&
   (chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, false, true, false, false, true, true, false, false] &&
   (chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, true, true, false, false, false, true, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, false, false, true, true, true, true, true, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, false, true, true, true, true, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, false, false, false, true, true, true] &&
   chartBranch scheduled .shell true false [false, true, false, true, true, false, false, true, false, true, false, false, false, false, false]))))))))))) = true := by
  native_decide

theorem t39 : chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, true, true, false, true, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp c3).1
theorem t40 : chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, true, true, true, false, true, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c3).2).1
theorem t41 : chartBranch scheduled .shell true false [true, true, false, false, false, true, true, true, true, true, false, true, false, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c3).2).2).1
theorem t42 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, true, false, false, true, true, false, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c3).2).2).2).1
theorem t43 : chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, false, false, false, false, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c3).2).2).2).2).1
theorem t44 : chartBranch scheduled .shell true false [false, true, false, false, true, false, true, false, true, false, true, false, false, true, false, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c3).2).2).2).2).2).1
theorem t45 : chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, false, true, false, false, true, true, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c3).2).2).2).2).2).2).1
theorem t46 : chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, true, true, false, false, false, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c3).2).2).2).2).2).2).2).1
theorem t47 : chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, false, false, true, true, true, true, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c3).2).2).2).2).2).2).2).2).1
theorem t48 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, false, true, true, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c3).2).2).2).2).2).2).2).2).2).1
theorem t49 : chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, false, false, false, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c3).2).2).2).2).2).2).2).2).2).2).1
theorem t50 : chartBranch scheduled .shell true false [false, true, false, true, true, false, false, true, false, true, false, false, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c3).2).2).2).2).2).2).2).2).2).2).2

theorem c4 :
    (chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, false, false, false, true, true, true, false] &&
   (chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, true, false, false, true, true, true, true] &&
   (chartBranch scheduled .shell true false [true, true, false, true, false, true, true, false, false, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, true, false, false, false, true, false, true, false, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, true, false, true, false, false, false, true, true, false, true, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, true, false, true, false, false, false, true, true, false, false, true, true] &&
   (chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, true, false, true, true, false, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, true, false, true, false, false, false, true, true, false, true] &&
   (chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, false, true, false, true, false, true, true, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, false, true, false, true, true, true, true, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, true, false, false, true, true, true] &&
   chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, true, true, true, false, true, false, false, false]))))))))))) = true := by
  native_decide

theorem t51 : chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, false, false, false, true, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp c4).1
theorem t52 : chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, true, false, false, true, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c4).2).1
theorem t53 : chartBranch scheduled .shell true false [true, true, false, true, false, true, true, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c4).2).2).1
theorem t54 : chartBranch scheduled .shell true false [true, true, false, false, false, true, false, false, false, true, false, true, false, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c4).2).2).2).1
theorem t55 : chartBranch scheduled .shell true false [false, true, false, true, true, true, false, true, false, false, false, true, true, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c4).2).2).2).2).1
theorem t56 : chartBranch scheduled .shell true false [true, true, false, false, true, false, true, false, false, false, true, true, false, false, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c4).2).2).2).2).2).1
theorem t57 : chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, true, false, true, true, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c4).2).2).2).2).2).2).1
theorem t58 : chartBranch scheduled .shell true false [false, true, false, true, false, false, true, false, true, false, false, false, true, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c4).2).2).2).2).2).2).2).1
theorem t59 : chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, false, true, false, true, false, true, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c4).2).2).2).2).2).2).2).2).1
theorem t60 : chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, false, true, false, true, true, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c4).2).2).2).2).2).2).2).2).2).1
theorem t61 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, true, false, false, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c4).2).2).2).2).2).2).2).2).2).2).1
theorem t62 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, true, true, true, false, true, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c4).2).2).2).2).2).2).2).2).2).2).2

theorem c5 :
    (chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, true, false, true, true, true, true, false, false, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, true, true, false, true, true, true, false, true, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, true, false, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, false, false, false, true, true, true, true, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, false, false, false, false, true, false, true, false, false, false, false, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false, true, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, true, false, true, true, false, false, false, false, true, false, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, false, false, false, false, false, true, true, false, true, false, true, true, true, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, false, true, true, false, true, false, true, false, false, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, false, true, true, true, true, false, true, true, false] &&
   (chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, true, true, false, true, false, true, false, true, true, false] &&
   chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, false, true, false, false, true, true, false, true, false]))))))))))) = true := by
  native_decide

theorem t63 : chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, true, false, true, true, true, true, false, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp c5).1
theorem t64 : chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, true, true, false, true, true, true, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c5).2).1
theorem t65 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, true, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c5).2).2).1
theorem t66 : chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, false, false, false, true, true, true, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c5).2).2).2).1
theorem t67 : chartBranch scheduled .shell true false [false, true, false, true, true, false, false, false, false, true, false, true, false, false, false, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c5).2).2).2).2).1
theorem t68 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c5).2).2).2).2).2).1
theorem t69 : chartBranch scheduled .shell true false [false, true, false, true, false, false, true, false, true, true, false, false, false, false, true, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c5).2).2).2).2).2).2).1
theorem t70 : chartBranch scheduled .shell true false [false, true, false, false, false, false, false, false, true, true, false, true, false, true, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c5).2).2).2).2).2).2).2).1
theorem t71 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, false, true, true, false, true, false, true, false, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c5).2).2).2).2).2).2).2).2).1
theorem t72 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, false, true, true, true, true, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c5).2).2).2).2).2).2).2).2).2).1
theorem t73 : chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, true, true, false, true, false, true, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c5).2).2).2).2).2).2).2).2).2).2).1
theorem t74 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, false, true, false, false, true, true, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c5).2).2).2).2).2).2).2).2).2).2).2

theorem c6 :
    (chartBranch scheduled .shell true false [false, true, false, false, false, false, false, false, true, true, true, true, false, false, true, true] &&
   (chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, false, true, true, true, true, false, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, false, true, false, true, true, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, true, false, true, true, true, false, false, true, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, true, false, false, true, true, true, true, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false] &&
   (chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, false, false, false, true, true, false, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, true, true, false, false, false, false, false, true, false, false, true, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, true, true, false, true, true, false, true, true, false, false] &&
   chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, true, true, true, false, false, true, false, true]))))))))))) = true := by
  native_decide

theorem t75 : chartBranch scheduled .shell true false [false, true, false, false, false, false, false, false, true, true, true, true, false, false, true, true] = true :=
  (Bool.and_eq_true_iff.mp c6).1
theorem t76 : chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, false, true, true, true, true, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c6).2).1
theorem t77 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, false, true, false, true, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c6).2).2).1
theorem t78 : chartBranch scheduled .shell true false [false, true, false, true, false, false, true, false, true, true, true, false, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c6).2).2).2).1
theorem t79 : chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, true, false, false, true, true, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c6).2).2).2).2).1
theorem t80 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c6).2).2).2).2).2).1
theorem t81 : chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c6).2).2).2).2).2).2).1
theorem t82 : chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, false, false, false, true, true, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c6).2).2).2).2).2).2).2).1
theorem t83 : chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c6).2).2).2).2).2).2).2).2).1
theorem t84 : chartBranch scheduled .shell true false [true, true, false, false, true, true, false, false, false, false, false, true, false, false, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c6).2).2).2).2).2).2).2).2).2).1
theorem t85 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, true, false, true, true, false, true, true, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c6).2).2).2).2).2).2).2).2).2).2).1
theorem t86 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, true, true, true, false, false, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c6).2).2).2).2).2).2).2).2).2).2).2

theorem c7 :
    (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, true, false, true, false, true, true, false, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, true, false, true, false, true, true, true, true, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, true, true, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, false, true, true, false, false, true, false, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, true, false, true, true, false, true, true, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, true, false, true, false, true, false, false, true, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, true, false, true, false, true, false, true, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, true, false, false, true, false, false, false, false, true, true, false, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, true, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, true, true, false, true, true, true, true, true, false] &&
   chartBranch scheduled .shell true false [false, true, false, true, false, false, true, true, true, true, true, true, false, true, false, false, false, true, false]))))))))))) = true := by
  native_decide

theorem t87 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, true, false, true, false, true, true, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp c7).1
theorem t88 : chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, true, false, true, false, true, true, true, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c7).2).1
theorem t89 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c7).2).2).1
theorem t90 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c7).2).2).2).1
theorem t91 : chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, false, true, true, false, false, true, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c7).2).2).2).2).1
theorem t92 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, true, false, true, true, false, true, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c7).2).2).2).2).2).1
theorem t93 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, true, false, true, false, true, false, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c7).2).2).2).2).2).2).1
theorem t94 : chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, true, false, true, false, true, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c7).2).2).2).2).2).2).2).1
theorem t95 : chartBranch scheduled .shell true false [false, true, false, true, false, false, true, false, false, true, false, false, false, false, true, true, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c7).2).2).2).2).2).2).2).2).1
theorem t96 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c7).2).2).2).2).2).2).2).2).2).1
theorem t97 : chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, true, true, false, true, true, true, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c7).2).2).2).2).2).2).2).2).2).2).1
theorem t98 : chartBranch scheduled .shell true false [false, true, false, true, false, false, true, true, true, true, true, true, false, true, false, false, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c7).2).2).2).2).2).2).2).2).2).2).2

theorem c8 :
    (chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, true, true, true, false, false, true, false, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, false, false, true, true, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, true, false, true, true, false, true, false, false, true, true, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, false, true, true, true, false, false, false] &&
   (chartBranch scheduled .shell true false [false, true, false, false, true, false, false, true, false, true, false, true, true, false, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, true, true, true, true, true, true, false, false, false, true, false] &&
   (chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, true, true, true, true, false, true, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, true, true, true, true, true, false, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, true, false, true, true, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, true, false, false, false, true, true, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, true, false, false, true, false, true, true, false] &&
   chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, true, true, true, false, false, true, true, true]))))))))))) = true := by
  native_decide

theorem t99 : chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, true, true, true, false, false, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp c8).1
theorem t100 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, false, false, true, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c8).2).1
theorem t101 : chartBranch scheduled .shell true false [false, true, false, true, false, false, true, false, true, true, false, true, false, false, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c8).2).2).1
theorem t102 : chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, false, true, true, true, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c8).2).2).2).1
theorem t103 : chartBranch scheduled .shell true false [false, true, false, false, true, false, false, true, false, true, false, true, true, false, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c8).2).2).2).2).1
theorem t104 : chartBranch scheduled .shell true false [false, true, false, true, false, false, true, true, true, true, true, true, false, false, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c8).2).2).2).2).2).1
theorem t105 : chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, true, true, true, true, false, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c8).2).2).2).2).2).2).1
theorem t106 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, true, true, true, true, true, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c8).2).2).2).2).2).2).2).1
theorem t107 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, true, false, true, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c8).2).2).2).2).2).2).2).2).1
theorem t108 : chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, true, false, false, false, true, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c8).2).2).2).2).2).2).2).2).2).1
theorem t109 : chartBranch scheduled .shell true false [false, true, false, true, true, true, true, false, true, false, false, true, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c8).2).2).2).2).2).2).2).2).2).2).1
theorem t110 : chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, true, true, true, false, false, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c8).2).2).2).2).2).2).2).2).2).2).2

theorem c9 :
    (chartBranch scheduled .shell true false [false, true, false, true, false, false, true, false, false, false, true, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, false, false, false, false, false, true, true, true, false, false, true, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, false, false, true, true, false, true, true, true, true] &&
   (chartBranch scheduled .shell true false [false, true, false, false, true, false, true, false, true, false, false, false, false, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, false, false, true, false, true, false, true, false, false, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, false, false, true, true, true, false, false, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, false, true, false, true, false, true, false, true, true, false, false, true, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, false, true, true, false, false, true, false, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, false, true, false, false, true, false, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, true, true, false, false, true, false, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, false] &&
   chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, false, true, false, true, false, false, true, true, true]))))))))))) = true := by
  native_decide

theorem t111 : chartBranch scheduled .shell true false [false, true, false, true, false, false, true, false, false, false, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp c9).1
theorem t112 : chartBranch scheduled .shell true false [false, true, false, false, false, false, false, false, true, true, true, false, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c9).2).1
theorem t113 : chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, false, false, true, true, false, true, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c9).2).2).1
theorem t114 : chartBranch scheduled .shell true false [false, true, false, false, true, false, true, false, true, false, false, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c9).2).2).2).1
theorem t115 : chartBranch scheduled .shell true false [false, true, false, true, true, false, false, true, false, true, false, true, false, false, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c9).2).2).2).2).1
theorem t116 : chartBranch scheduled .shell true false [false, true, false, true, true, false, true, false, false, false, true, true, true, false, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c9).2).2).2).2).2).1
theorem t117 : chartBranch scheduled .shell true false [false, true, false, false, true, false, true, false, true, false, true, true, false, false, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c9).2).2).2).2).2).2).1
theorem t118 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, false, true, true, false, false, true, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c9).2).2).2).2).2).2).2).1
theorem t119 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, false, true, false, false, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c9).2).2).2).2).2).2).2).2).1
theorem t120 : chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, true, true, false, false, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c9).2).2).2).2).2).2).2).2).2).1
theorem t121 : chartBranch scheduled .shell true false [true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c9).2).2).2).2).2).2).2).2).2).2).1
theorem t122 : chartBranch scheduled .shell true false [true, false, false, false, true, false, false, false, false, true, false, true, false, false, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c9).2).2).2).2).2).2).2).2).2).2).2

theorem c10 :
    (chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, true, true, false, true, false, true, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, false, false, false, false, false, true, false, false, false, true, true, true, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, true, true, true, false, true, true, true, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, true, true, true, false, false, true, false, true, false, false, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, true, true, true, true, true, false, false, true, false, false, false, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, false, false, false, false, true, false, true, true] &&
   (chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, true, false, false, true, true, false, false] &&
   (chartBranch scheduled .shell true false [false, true, false, false, false, false, false, false, true, false, false, false, false, true, false, true] &&
   (chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, true, true, false, false, true, true, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, true, false, false, true, true, false] &&
   chartBranch scheduled .shell true false [false, true, false, true, false, false, true, false, true, true, true, false, true, false, true, true, true]))))))))))) = true := by
  native_decide

theorem t123 : chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, true, true, false, true, false, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp c10).1
theorem t124 : chartBranch scheduled .shell true false [false, true, false, false, false, false, false, false, true, false, false, false, true, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c10).2).1
theorem t125 : chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, true, true, true, false, true, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c10).2).2).1
theorem t126 : chartBranch scheduled .shell true false [true, true, false, false, true, true, true, false, false, true, false, true, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c10).2).2).2).1
theorem t127 : chartBranch scheduled .shell true false [true, true, false, false, true, true, true, true, true, false, false, true, false, false, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c10).2).2).2).2).1
theorem t128 : chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c10).2).2).2).2).2).1
theorem t129 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, false, false, false, false, false, true, false, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c10).2).2).2).2).2).2).1
theorem t130 : chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, true, false, false, true, true, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c10).2).2).2).2).2).2).2).1
theorem t131 : chartBranch scheduled .shell true false [false, true, false, false, false, false, false, false, true, false, false, false, false, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c10).2).2).2).2).2).2).2).2).1
theorem t132 : chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, true, true, false, false, true, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c10).2).2).2).2).2).2).2).2).2).1
theorem t133 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, true, false, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c10).2).2).2).2).2).2).2).2).2).2).1
theorem t134 : chartBranch scheduled .shell true false [false, true, false, true, false, false, true, false, true, true, true, false, true, false, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c10).2).2).2).2).2).2).2).2).2).2).2

theorem c11 :
    (chartBranch scheduled .shell true false [true, true, false, false, false, false, true, true, true, true, true, true, false, true, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, true, false] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, false, true, false, true, true, true, true, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, true, true, false, false, false, false] &&
   (chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, true] &&
   (chartBranch scheduled .shell true false [true, true, false, false, false, false, true, true, false, true, true, true, false, false, false, true, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, false, true, true, true, false, true, true] &&
   (chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false] &&
   (chartBranch scheduled .shell true false [false, true, false, true, true, false, false, true, false, true, false, true, true, true, false, true] &&
   (chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, true, true, false, true, true, false, true] &&
   chartBranch scheduled .shell true false [true, true, false, false, true, false, true, false, false, false, true, false, false, true, true, false])))))))))) = true := by
  native_decide

theorem t135 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, true, true, true, true, true, false, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp c11).1
theorem t136 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c11).2).1
theorem t137 : chartBranch scheduled .shell true false [true, true, false, false, false, false, false, false, false, false, true, false, true, true, true, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c11).2).2).1
theorem t138 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, false, true, true, false, false, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c11).2).2).2).1
theorem t139 : chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c11).2).2).2).2).1
theorem t140 : chartBranch scheduled .shell true false [true, true, false, false, false, false, true, true, false, true, true, true, false, false, false, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c11).2).2).2).2).2).1
theorem t141 : chartBranch scheduled .shell true false [false, true, false, true, true, false, true, true, true, false, true, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c11).2).2).2).2).2).2).1
theorem t142 : chartBranch scheduled .shell true false [false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c11).2).2).2).2).2).2).2).1
theorem t143 : chartBranch scheduled .shell true false [false, true, false, true, true, false, false, true, false, true, false, true, true, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c11).2).2).2).2).2).2).2).2).1
theorem t144 : chartBranch scheduled .shell true false [false, true, false, true, false, false, false, false, true, true, true, false, true, true, false, true] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c11).2).2).2).2).2).2).2).2).2).1
theorem t145 : chartBranch scheduled .shell true false [true, true, false, false, true, false, true, false, false, false, true, false, false, true, true, false] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c11).2).2).2).2).2).2).2).2).2).2

end DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001
