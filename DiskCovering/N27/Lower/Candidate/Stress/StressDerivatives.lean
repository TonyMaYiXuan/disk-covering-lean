module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Part01

@[expose] public section

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

namespace DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit
open Certificates.Derivatives.Upper.StressChart.Circuit (drv100_0 drv100_1 drv100_2 drv100_3 drv100_4 drv103_0 drv103_1 drv103_2 drv103_3 drv103_4 drv104_0 drv104_1 drv104_2 drv104_3 drv104_4 drv119_0 drv119_1 drv119_2 drv119_3 drv119_4 drv121_0 drv121_1 drv121_2 drv121_3 drv121_4 drv123_0 drv123_1 drv123_2 drv123_3 drv123_4 drv125_0 drv125_1 drv125_2 drv125_3 drv125_4 drv127_0 drv127_1 drv127_2 drv127_3 drv127_4 drv128_0 drv128_1 drv128_2 drv128_3 drv128_4 drv130_0 drv130_1 drv130_2 drv130_3 drv130_4 drv132_0 drv132_1 drv132_2 drv132_3 drv132_4 drv4_0 drv4_1 drv4_2 drv4_3 drv4_4 drv61_0 drv61_1 drv61_2 drv61_3 drv61_4 drv62_0 drv62_1 drv62_2 drv62_3 drv62_4 drv71_0 drv71_1 drv71_2 drv71_3 drv71_4 drv73_0 drv73_1 drv73_2 drv73_3 drv73_4 drv77_0 drv77_1 drv77_2 drv77_3 drv77_4 drv82_0 drv82_1 drv82_2 drv82_3 drv82_4 drv83_0 drv83_1 drv83_2 drv83_3 drv83_4 drv84_0 drv84_1 drv84_2 drv84_3 drv84_4 drv85_0 drv85_1 drv85_2 drv85_3 drv85_4 drv86_0 drv86_1 drv86_2 drv86_3 drv86_4 drv87_0 drv87_1 drv87_2 drv87_3 drv87_4)
open Certificates.Circuit.Upper.StressChart (v0 v1 v10 v100 v101 v102 v103 v104 v105 v106 v107 v108 v109 v11 v110 v111 v112 v113 v114 v115 v116 v117 v118 v119 v12 v120 v121 v122 v123 v124 v125 v126 v127 v128 v129 v13 v130 v131 v132 v14 v15 v16 v17 v18 v19 v2 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v3 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v4 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 v54 v55 v56 v57 v58 v59 v60 v61 v62 v63 v64 v65 v66 v67 v68 v69 v70 v71 v72 v73 v74 v75 v76 v77 v78 v79 v8 v80 v81 v82 v83 v84 v85 v86 v87 v88 v89 v9 v90 v91 v92 v93 v94 v95 v96 v97 v98 v99)
open DiskCovering.N27.Upper (c0 c2 q14_coordinates q2 reflectedQ reflection representativeWitness)
open scoped Exact.Interval.ArithmeticDAG BigOperators Matrix

theorem coordinate_0 (z : Root.Vector) : v61 z = chartMap z 0 := by
  simp only [v61, v60, v47, v46, v45, v44, v43, v42, v41, v12, v10, v4, v3, chartMap, DiskCovering.N27.Upper.Configuration.a, Root.Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, Matrix.cons_val]

theorem coordinate_1 (z : Root.Vector) : v62 z = chartMap z 1 := by
  simp only [v62, v49, v48, v46, v45, v42, v41, v16, v12, v10, v4, v3, chartMap, DiskCovering.N27.Upper.Configuration.b, Root.Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, Matrix.cons_val]

theorem coordinate_2 (z : Root.Vector) : v77 z = chartMap z 2 := by
  simp only [v77, v76, v75, v74, v71, v70, v69, v68, v67, v66, v65, v64, v63, v62, v61, v60, v59, v56, v55, v54, v53, v52, v51, v50, v49, v48, v47, v46, v45, v44, v43, v42, v41, v31, v30, v29, v28, v27, v26, v25, v24, v23, v22, v21, v20, v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v4, v3, v2, v1, v0, chartMap, DiskCovering.N27.Upper.Configuration.a, DiskCovering.N27.Upper.Configuration.b, DiskCovering.N27.Upper.Configuration.c, DiskCovering.N27.Upper.Configuration.reflectionDen, DiskCovering.N27.Upper.Configuration.reflectedX, Root.Chart.D, Root.Chart.E, Root.Chart.F, Root.Chart.J, Root.Chart.G, Root.Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, pow_two, Matrix.cons_val]
  ring

theorem coordinate_3 (z : Root.Vector) : v82 z = chartMap z 3 := by
  simp only [v82, v81, v80, v79, v78, v73, v72, v69, v67, v66, v65, v64, v63, v62, v61, v60, v58, v57, v55, v54, v51, v50, v49, v48, v47, v46, v45, v44, v43, v42, v41, v36, v35, v34, v33, v32, v31, v28, v24, v20, v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v4, v3, v2, v1, v0, chartMap, DiskCovering.N27.Upper.Configuration.a, DiskCovering.N27.Upper.Configuration.b, DiskCovering.N27.Upper.Configuration.d, DiskCovering.N27.Upper.Configuration.reflectionDen, DiskCovering.N27.Upper.Configuration.reflectedY, Root.Chart.D, Root.Chart.E, Root.Chart.F, Root.Chart.H, Root.Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, pow_two, Matrix.cons_val]
  ring

theorem coordinate_4 (z : Root.Vector) : v83 z = chartMap z 4 := by
  simp only [v83, v40, v39, v38, v37, v36, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24, v23, v22, v20, v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v4, v1, v0, chartMap, DiskCovering.N27.Upper.Configuration.e, Root.Chart.D, Root.Chart.E, Root.Chart.F, Root.Chart.G, Root.Chart.H, Root.Chart.outer, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, Matrix.cons_val]

theorem coordinate_5 (z : Root.Vector) : v84 z = chartMap z 5 := by
  simp only [v84, v20, v19, v18, v17, v16, v11, v10, v9, v8, v4, v0, chartMap, DiskCovering.N27.Upper.Configuration.f, Root.Chart.D, Root.Chart.F, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, Matrix.cons_val]

theorem coordinate_6 (z : Root.Vector) : v85 z = chartMap z 6 := by
  simp only [v85, v30, v29, v28, v27, v26, v25, v24, v23, v22, v20, v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v4, v1, v0, chartMap, DiskCovering.N27.Upper.Configuration.g, Root.Chart.D, Root.Chart.E, Root.Chart.F, Root.Chart.G, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, Matrix.cons_val]

theorem coordinate_7 (z : Root.Vector) : v86 z = chartMap z 7 := by
  simp only [v86, v36, v35, v34, v33, v32, v31, v28, v24, v20, v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v4, v1, v0, chartMap, DiskCovering.N27.Upper.Configuration.h, Root.Chart.D, Root.Chart.E, Root.Chart.F, Root.Chart.H, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, Matrix.cons_val]

theorem coordinate_8 (z : Root.Vector) : v87 z = chartMap z 8 := by
  simp only [v87, v21, v19, v17, v16, v11, v10, v9, v8, v4, v0, chartMap, DiskCovering.N27.Upper.Configuration.j, Root.Chart.D, Root.Chart.J, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, Matrix.cons_val]

theorem coordinate_9 (z : Root.Vector) : v123 z = chartMap z 9 := by
  simp only [v123, v122, v121, v120, v85, v61, v60, v59, v56, v55, v54, v53, v52, v51, v50, v47, v46, v45, v44, v43, v42, v41, v30, v29, v28, v27, v26, v25, v24, v23, v22, v21, v20, v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v4, v3, v2, v1, v0, chartMap, representativeWitness, DiskCovering.N27.Upper.Configuration.a, DiskCovering.N27.Upper.Configuration.b, DiskCovering.N27.Upper.Configuration.e, DiskCovering.N27.Upper.Configuration.f, DiskCovering.N27.Upper.Configuration.g, DiskCovering.N27.Upper.Configuration.h, DiskCovering.N27.Upper.Configuration.j, Root.Chart.D, Root.Chart.E, Root.Chart.F, Root.Chart.J, Root.Chart.G, Root.Chart.H, Root.Chart.outer, Root.Chart.P, Root.Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, Matrix.cons_val]

theorem coordinate_10 (z : Root.Vector) : v127 z = chartMap z 10 := by
  simp only [v127, v126, v125, v124, v86, v62, v58, v57, v55, v54, v51, v50, v49, v48, v46, v45, v42, v41, v36, v35, v34, v33, v32, v31, v28, v24, v20, v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v4, v3, v2, v1, v0, chartMap, representativeWitness, DiskCovering.N27.Upper.Configuration.a, DiskCovering.N27.Upper.Configuration.b, DiskCovering.N27.Upper.Configuration.e, DiskCovering.N27.Upper.Configuration.f, DiskCovering.N27.Upper.Configuration.g, DiskCovering.N27.Upper.Configuration.h, DiskCovering.N27.Upper.Configuration.j, Root.Chart.D, Root.Chart.E, Root.Chart.F, Root.Chart.J, Root.Chart.G, Root.Chart.H, Root.Chart.outer, Root.Chart.P, Root.Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, Matrix.cons_val]

theorem coordinate_11 (z : Root.Vector) : v121 z = chartMap z 11 := by
  simp only [v121, v59, v56, v55, v54, v53, v52, v51, v50, v21, v19, v17, v16, v12, v11, v10, v9, v8, v4, v2, v0, chartMap, representativeWitness, DiskCovering.N27.Upper.Configuration.a, DiskCovering.N27.Upper.Configuration.b, DiskCovering.N27.Upper.Configuration.e, DiskCovering.N27.Upper.Configuration.f, DiskCovering.N27.Upper.Configuration.g, DiskCovering.N27.Upper.Configuration.h, DiskCovering.N27.Upper.Configuration.j, Root.Chart.D, Root.Chart.E, Root.Chart.F, Root.Chart.J, Root.Chart.G, Root.Chart.H, Root.Chart.outer, Root.Chart.P, Root.Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, Matrix.cons_val]

theorem coordinate_12 (z : Root.Vector) : v125 z = chartMap z 12 := by
  simp only [v125, v58, v57, v55, v54, v51, v50, v16, v12, v10, v4, v2, chartMap, representativeWitness, DiskCovering.N27.Upper.Configuration.a, DiskCovering.N27.Upper.Configuration.b, DiskCovering.N27.Upper.Configuration.e, DiskCovering.N27.Upper.Configuration.f, DiskCovering.N27.Upper.Configuration.g, DiskCovering.N27.Upper.Configuration.h, DiskCovering.N27.Upper.Configuration.j, Root.Chart.D, Root.Chart.E, Root.Chart.F, Root.Chart.J, Root.Chart.G, Root.Chart.H, Root.Chart.outer, Root.Chart.P, Root.Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, Matrix.cons_val]

theorem coordinate_13 (z : Root.Vector) : v128 z = chartMap z 13 := by
  simp only [v128, v83, v40, v39, v38, v37, v36, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24, v23, v22, v20, v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v4, v1, v0, chartMap, DiskCovering.N27.Upper.Configuration.e, Root.Chart.D, Root.Chart.E, Root.Chart.F, Root.Chart.G, Root.Chart.H, Root.Chart.outer, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, Matrix.cons_val]

theorem coordinate_14 (z : Root.Vector) : v130 z = chartMap z 14 := by
  simp only [v130, v129, v87, v21, v19, v17, v16, v11, v10, v9, v8, v4, v0, chartMap, DiskCovering.N27.Upper.Configuration.j, Root.Chart.D, Root.Chart.J, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, Matrix.cons_val]

theorem coordinate_15 (z : Root.Vector) : v132 z = chartMap z 15 := by
  simp only [v132, v131, v84, v20, v19, v18, v17, v16, v11, v10, v9, v8, v4, v0, chartMap, DiskCovering.N27.Upper.Configuration.f, Root.Chart.D, Root.Chart.F, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, Matrix.cons_val]

theorem coordinate_16 (z : Root.Vector) : v71 z = chartMap z 16 := by
  simp only [v71, v70, v69, v68, v67, v66, v65, v64, v63, v62, v61, v60, v49, v48, v47, v46, v45, v44, v43, v42, v41, v31, v16, v12, v10, v4, v3, chartMap, q14_coordinates, DiskCovering.N27.Upper.Configuration.a, DiskCovering.N27.Upper.Configuration.b, DiskCovering.N27.Upper.Configuration.reflectionDen, DiskCovering.N27.Upper.Configuration.reflectedX, DiskCovering.N27.Upper.Configuration.reflectedY, Root.Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, pow_two, Matrix.cons_val]
  ring

theorem coordinate_17 (z : Root.Vector) : v73 z = chartMap z 17 := by
  simp only [v73, v72, v69, v67, v66, v65, v64, v63, v62, v61, v60, v49, v48, v47, v46, v45, v44, v43, v42, v41, v16, v12, v10, v4, v3, chartMap, q14_coordinates, DiskCovering.N27.Upper.Configuration.a, DiskCovering.N27.Upper.Configuration.b, DiskCovering.N27.Upper.Configuration.reflectionDen, DiskCovering.N27.Upper.Configuration.reflectedX, DiskCovering.N27.Upper.Configuration.reflectedY, Root.Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, pow_two, Matrix.cons_val]
  ring

theorem coordinate_18 (z : Root.Vector) : v100 z = chartMap z 18 := by
  simp only [v100, v99, v98, v97, v96, v95, v94, v93, v92, v91, v90, v89, v88, v82, v81, v80, v79, v78, v77, v76, v75, v74, v73, v72, v71, v70, v69, v68, v67, v66, v65, v64, v63, v62, v61, v60, v59, v58, v57, v56, v55, v54, v53, v52, v51, v50, v49, v48, v47, v46, v45, v44, v43, v42, v41, v36, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24, v23, v22, v21, v20, v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v4, v3, v2, v1, v0, chartMap, q2, c2, q14_coordinates, reflection, DiskCovering.N27.Upper.Configuration.a, DiskCovering.N27.Upper.Configuration.b, DiskCovering.N27.Upper.Configuration.c, DiskCovering.N27.Upper.Configuration.d, DiskCovering.N27.Upper.Configuration.reflectionDen, DiskCovering.N27.Upper.Configuration.reflectedX, DiskCovering.N27.Upper.Configuration.reflectedY, Root.Chart.D, Root.Chart.E, Root.Chart.F, Root.Chart.J, Root.Chart.G, Root.Chart.H, Root.Chart.unit, Root.Chart.weightedNorm, Root.Chart.weightedDot, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, pow_two, Matrix.cons_val]
  ring

theorem coordinate_19 (z : Root.Vector) : v103 z = chartMap z 19 := by
  simp only [v103, v102, v101, v97, v96, v95, v94, v93, v92, v91, v90, v89, v88, v82, v81, v80, v79, v78, v77, v76, v75, v74, v73, v72, v71, v70, v69, v68, v67, v66, v65, v64, v63, v62, v61, v60, v59, v58, v57, v56, v55, v54, v53, v52, v51, v50, v49, v48, v47, v46, v45, v44, v43, v42, v41, v36, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24, v23, v22, v21, v20, v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v4, v3, v2, v1, v0, chartMap, q2, c2, q14_coordinates, reflection, DiskCovering.N27.Upper.Configuration.a, DiskCovering.N27.Upper.Configuration.b, DiskCovering.N27.Upper.Configuration.c, DiskCovering.N27.Upper.Configuration.d, DiskCovering.N27.Upper.Configuration.reflectionDen, DiskCovering.N27.Upper.Configuration.reflectedX, DiskCovering.N27.Upper.Configuration.reflectedY, Root.Chart.D, Root.Chart.E, Root.Chart.F, Root.Chart.J, Root.Chart.G, Root.Chart.H, Root.Chart.unit, Root.Chart.weightedNorm, Root.Chart.weightedDot, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg, pow_two, Matrix.cons_val]
  ring

theorem coordinate_20 (z : Root.Vector) : v4 z = chartMap z 20 := by
  simp only [v4, chartMap, Matrix.cons_val]

theorem scale_binding (z : Root.Vector) : v104 z = (scale) z := by
  simp only [v104, v95, v94, v93, v89, v82, v81, v80, v79, v78, v77, v76, v75, v74, v73, v72, v71, v70, v69, v68, v67, v66, v65, v64, v63, v62, v61, v60, v59, v58, v57, v56, v55, v54, v53, v52, v51, v50, v49, v48, v47, v46, v45, v44, v43, v42, v41, v36, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24, v23, v22, v21, v20, v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v4, v3, v2, v1, v0, scale,n0,n2,c0,c2,DiskCovering.N27.Upper.Configuration.a,DiskCovering.N27.Upper.Configuration.b,DiskCovering.N27.Upper.Configuration.c,DiskCovering.N27.Upper.Configuration.d,DiskCovering.N27.Upper.Configuration.reflectionDen,DiskCovering.N27.Upper.Configuration.reflectedX,DiskCovering.N27.Upper.Configuration.reflectedY,Root.Chart.D,Root.Chart.E,Root.Chart.F,Root.Chart.J,Root.Chart.G,Root.Chart.H,Root.Chart.unit,Root.Chart.weightedNorm,Root.Chart.weightedDot,Rat.cast_ofNat,Rat.cast_one,div_eq_mul_inv,sub_eq_add_neg,pow_two]
  ring

theorem coefficient_binding (z : Root.Vector) : v119 z = (fun z => n0 z*closureFactor z) z := by
  simp only [v119, v118, v117, v116, v115, v114, v113, v112, v111, v110, v109, v108, v107, v106, v105, v78, v73, v72, v71, v70, v69, v68, v67, v66, v65, v64, v63, v62, v61, v60, v49, v48, v47, v46, v45, v44, v43, v42, v41, v40, v39, v38, v37, v36, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24, v23, v22, v20, v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v4, v3, v1, v0, n0,closureFactor,c0,q14_coordinates,reflectedQ,DiskCovering.N27.Upper.Configuration.a,DiskCovering.N27.Upper.Configuration.b,DiskCovering.N27.Upper.Configuration.reflectionDen,DiskCovering.N27.Upper.Configuration.reflectedX,DiskCovering.N27.Upper.Configuration.reflectedY,Root.Chart.D,Root.Chart.E,Root.Chart.F,Root.Chart.G,Root.Chart.H,Root.Chart.outer,Root.Chart.K,Root.Chart.unit,Root.Chart.weightedNorm,Root.Chart.weightedDot,Rat.cast_ofNat,Rat.cast_one,div_eq_mul_inv,sub_eq_add_neg,pow_two]
  ring

theorem chartMap_hasDerivAt (z : Root.Vector) (hz : Root.InBox z)
    (i : Fin 21) (j : Fin 5) :
    HasDerivAt (fun t => chartMap (Function.update z (Root.Chart.chartIndex j) t) i)
      (tangent z i j) (z (Root.Chart.chartIndex j)) := by
  fin_cases i <;> fin_cases j
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_0,Fin.reduceFinMk,Matrix.cons_val]
      using drv61_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_0,Fin.reduceFinMk,Matrix.cons_val]
      using drv61_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_0,Fin.reduceFinMk,Matrix.cons_val]
      using drv61_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_0,Fin.reduceFinMk,Matrix.cons_val]
      using drv61_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_0,Fin.reduceFinMk,Matrix.cons_val]
      using drv61_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_1,Fin.reduceFinMk,Matrix.cons_val]
      using drv62_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_1,Fin.reduceFinMk,Matrix.cons_val]
      using drv62_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_1,Fin.reduceFinMk,Matrix.cons_val]
      using drv62_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_1,Fin.reduceFinMk,Matrix.cons_val]
      using drv62_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_1,Fin.reduceFinMk,Matrix.cons_val]
      using drv62_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_2,Fin.reduceFinMk,Matrix.cons_val]
      using drv77_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_2,Fin.reduceFinMk,Matrix.cons_val]
      using drv77_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_2,Fin.reduceFinMk,Matrix.cons_val]
      using drv77_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_2,Fin.reduceFinMk,Matrix.cons_val]
      using drv77_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_2,Fin.reduceFinMk,Matrix.cons_val]
      using drv77_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_3,Fin.reduceFinMk,Matrix.cons_val]
      using drv82_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_3,Fin.reduceFinMk,Matrix.cons_val]
      using drv82_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_3,Fin.reduceFinMk,Matrix.cons_val]
      using drv82_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_3,Fin.reduceFinMk,Matrix.cons_val]
      using drv82_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_3,Fin.reduceFinMk,Matrix.cons_val]
      using drv82_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_4,Fin.reduceFinMk,Matrix.cons_val]
      using drv83_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_4,Fin.reduceFinMk,Matrix.cons_val]
      using drv83_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_4,Fin.reduceFinMk,Matrix.cons_val]
      using drv83_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_4,Fin.reduceFinMk,Matrix.cons_val]
      using drv83_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_4,Fin.reduceFinMk,Matrix.cons_val]
      using drv83_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_5,Fin.reduceFinMk,Matrix.cons_val]
      using drv84_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_5,Fin.reduceFinMk,Matrix.cons_val]
      using drv84_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_5,Fin.reduceFinMk,Matrix.cons_val]
      using drv84_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_5,Fin.reduceFinMk,Matrix.cons_val]
      using drv84_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_5,Fin.reduceFinMk,Matrix.cons_val]
      using drv84_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_6,Fin.reduceFinMk,Matrix.cons_val]
      using drv85_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_6,Fin.reduceFinMk,Matrix.cons_val]
      using drv85_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_6,Fin.reduceFinMk,Matrix.cons_val]
      using drv85_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_6,Fin.reduceFinMk,Matrix.cons_val]
      using drv85_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_6,Fin.reduceFinMk,Matrix.cons_val]
      using drv85_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_7,Fin.reduceFinMk,Matrix.cons_val]
      using drv86_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_7,Fin.reduceFinMk,Matrix.cons_val]
      using drv86_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_7,Fin.reduceFinMk,Matrix.cons_val]
      using drv86_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_7,Fin.reduceFinMk,Matrix.cons_val]
      using drv86_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_7,Fin.reduceFinMk,Matrix.cons_val]
      using drv86_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_8,Fin.reduceFinMk,Matrix.cons_val]
      using drv87_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_8,Fin.reduceFinMk,Matrix.cons_val]
      using drv87_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_8,Fin.reduceFinMk,Matrix.cons_val]
      using drv87_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_8,Fin.reduceFinMk,Matrix.cons_val]
      using drv87_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_8,Fin.reduceFinMk,Matrix.cons_val]
      using drv87_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_9,Fin.reduceFinMk,Matrix.cons_val]
      using drv123_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_9,Fin.reduceFinMk,Matrix.cons_val]
      using drv123_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_9,Fin.reduceFinMk,Matrix.cons_val]
      using drv123_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_9,Fin.reduceFinMk,Matrix.cons_val]
      using drv123_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_9,Fin.reduceFinMk,Matrix.cons_val]
      using drv123_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_10,Fin.reduceFinMk,Matrix.cons_val]
      using drv127_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_10,Fin.reduceFinMk,Matrix.cons_val]
      using drv127_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_10,Fin.reduceFinMk,Matrix.cons_val]
      using drv127_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_10,Fin.reduceFinMk,Matrix.cons_val]
      using drv127_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_10,Fin.reduceFinMk,Matrix.cons_val]
      using drv127_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_11,Fin.reduceFinMk,Matrix.cons_val]
      using drv121_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_11,Fin.reduceFinMk,Matrix.cons_val]
      using drv121_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_11,Fin.reduceFinMk,Matrix.cons_val]
      using drv121_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_11,Fin.reduceFinMk,Matrix.cons_val]
      using drv121_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_11,Fin.reduceFinMk,Matrix.cons_val]
      using drv121_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_12,Fin.reduceFinMk,Matrix.cons_val]
      using drv125_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_12,Fin.reduceFinMk,Matrix.cons_val]
      using drv125_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_12,Fin.reduceFinMk,Matrix.cons_val]
      using drv125_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_12,Fin.reduceFinMk,Matrix.cons_val]
      using drv125_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_12,Fin.reduceFinMk,Matrix.cons_val]
      using drv125_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_13,Fin.reduceFinMk,Matrix.cons_val]
      using drv128_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_13,Fin.reduceFinMk,Matrix.cons_val]
      using drv128_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_13,Fin.reduceFinMk,Matrix.cons_val]
      using drv128_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_13,Fin.reduceFinMk,Matrix.cons_val]
      using drv128_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_13,Fin.reduceFinMk,Matrix.cons_val]
      using drv128_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_14,Fin.reduceFinMk,Matrix.cons_val]
      using drv130_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_14,Fin.reduceFinMk,Matrix.cons_val]
      using drv130_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_14,Fin.reduceFinMk,Matrix.cons_val]
      using drv130_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_14,Fin.reduceFinMk,Matrix.cons_val]
      using drv130_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_14,Fin.reduceFinMk,Matrix.cons_val]
      using drv130_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_15,Fin.reduceFinMk,Matrix.cons_val]
      using drv132_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_15,Fin.reduceFinMk,Matrix.cons_val]
      using drv132_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_15,Fin.reduceFinMk,Matrix.cons_val]
      using drv132_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_15,Fin.reduceFinMk,Matrix.cons_val]
      using drv132_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_15,Fin.reduceFinMk,Matrix.cons_val]
      using drv132_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_16,Fin.reduceFinMk,Matrix.cons_val]
      using drv71_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_16,Fin.reduceFinMk,Matrix.cons_val]
      using drv71_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_16,Fin.reduceFinMk,Matrix.cons_val]
      using drv71_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_16,Fin.reduceFinMk,Matrix.cons_val]
      using drv71_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_16,Fin.reduceFinMk,Matrix.cons_val]
      using drv71_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_17,Fin.reduceFinMk,Matrix.cons_val]
      using drv73_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_17,Fin.reduceFinMk,Matrix.cons_val]
      using drv73_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_17,Fin.reduceFinMk,Matrix.cons_val]
      using drv73_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_17,Fin.reduceFinMk,Matrix.cons_val]
      using drv73_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_17,Fin.reduceFinMk,Matrix.cons_val]
      using drv73_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_18,Fin.reduceFinMk,Matrix.cons_val]
      using drv100_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_18,Fin.reduceFinMk,Matrix.cons_val]
      using drv100_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_18,Fin.reduceFinMk,Matrix.cons_val]
      using drv100_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_18,Fin.reduceFinMk,Matrix.cons_val]
      using drv100_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_18,Fin.reduceFinMk,Matrix.cons_val]
      using drv100_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_19,Fin.reduceFinMk,Matrix.cons_val]
      using drv103_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_19,Fin.reduceFinMk,Matrix.cons_val]
      using drv103_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_19,Fin.reduceFinMk,Matrix.cons_val]
      using drv103_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_19,Fin.reduceFinMk,Matrix.cons_val]
      using drv103_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_19,Fin.reduceFinMk,Matrix.cons_val]
      using drv103_4 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_20,Fin.reduceFinMk,Matrix.cons_val]
      using drv4_0 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_20,Fin.reduceFinMk,Matrix.cons_val]
      using drv4_1 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_20,Fin.reduceFinMk,Matrix.cons_val]
      using drv4_2 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_20,Fin.reduceFinMk,Matrix.cons_val]
      using drv4_3 z hz
  · simpa only [Root.Chart.chartIndex,tangent,coordinate_20,Fin.reduceFinMk,Matrix.cons_val]
      using drv4_4 z hz
theorem scale_differentiable (z : Root.Vector) (hz : Root.InBox z) (j : Fin 5) :
    DifferentiableAt ℝ (fun t => scale (Function.update z (Root.Chart.chartIndex j) t))
      (z (Root.Chart.chartIndex j)) := by
  fin_cases j
  · simpa only [Root.Chart.chartIndex,scale_binding,Fin.reduceFinMk] using (drv104_0 z hz).differentiableAt
  · simpa only [Root.Chart.chartIndex,scale_binding,Fin.reduceFinMk] using (drv104_1 z hz).differentiableAt
  · simpa only [Root.Chart.chartIndex,scale_binding,Fin.reduceFinMk] using (drv104_2 z hz).differentiableAt
  · simpa only [Root.Chart.chartIndex,scale_binding,Fin.reduceFinMk] using (drv104_3 z hz).differentiableAt
  · simpa only [Root.Chart.chartIndex,scale_binding,Fin.reduceFinMk] using (drv104_4 z hz).differentiableAt
theorem coefficient_differentiable (z : Root.Vector) (hz : Root.InBox z) (j : Fin 5) :
    DifferentiableAt ℝ (fun t => (fun z => n0 z*closureFactor z) (Function.update z (Root.Chart.chartIndex j) t))
      (z (Root.Chart.chartIndex j)) := by
  fin_cases j
  · simpa only [Root.Chart.chartIndex,coefficient_binding,Fin.reduceFinMk] using (drv119_0 z hz).differentiableAt
  · simpa only [Root.Chart.chartIndex,coefficient_binding,Fin.reduceFinMk] using (drv119_1 z hz).differentiableAt
  · simpa only [Root.Chart.chartIndex,coefficient_binding,Fin.reduceFinMk] using (drv119_2 z hz).differentiableAt
  · simpa only [Root.Chart.chartIndex,coefficient_binding,Fin.reduceFinMk] using (drv119_3 z hz).differentiableAt
  · simpa only [Root.Chart.chartIndex,coefficient_binding,Fin.reduceFinMk] using (drv119_4 z hz).differentiableAt

end DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit
