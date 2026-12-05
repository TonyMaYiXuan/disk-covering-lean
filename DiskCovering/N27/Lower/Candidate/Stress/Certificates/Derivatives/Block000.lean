module

public import DiskCovering.N27.Root.CircuitDerivatives.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv0_0 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v0 (Function.update z (0 : Fin 8) t)) (v10 z) (z 0) :=
  by simpa only [v0, v10, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_self z 0

theorem drv0_1 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v0 (Function.update z (1 : Fin 8) t)) (v133 z) (z 1) :=
  by simpa only [v0, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 1 0 (by decide)

theorem drv0_2 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v0 (Function.update z (2 : Fin 8) t)) (v133 z) (z 2) :=
  by simpa only [v0, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 2 0 (by decide)

theorem drv0_3 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v0 (Function.update z (3 : Fin 8) t)) (v133 z) (z 3) :=
  by simpa only [v0, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 3 0 (by decide)

theorem drv0_4 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v0 (Function.update z (4 : Fin 8) t)) (v133 z) (z 4) :=
  by simpa only [v0, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 4 0 (by decide)

theorem drv1_0 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v1 (Function.update z (0 : Fin 8) t)) (v133 z) (z 0) :=
  by simpa only [v1, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 0 1 (by decide)

theorem drv1_1 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v1 (Function.update z (1 : Fin 8) t)) (v10 z) (z 1) :=
  by simpa only [v1, v10, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_self z 1

theorem drv1_2 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v1 (Function.update z (2 : Fin 8) t)) (v133 z) (z 2) :=
  by simpa only [v1, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 2 1 (by decide)

theorem drv1_3 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v1 (Function.update z (3 : Fin 8) t)) (v133 z) (z 3) :=
  by simpa only [v1, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 3 1 (by decide)

theorem drv1_4 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v1 (Function.update z (4 : Fin 8) t)) (v133 z) (z 4) :=
  by simpa only [v1, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 4 1 (by decide)

theorem drv2_0 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v2 (Function.update z (0 : Fin 8) t)) (v133 z) (z 0) :=
  by simpa only [v2, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 0 2 (by decide)

theorem drv2_1 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v2 (Function.update z (1 : Fin 8) t)) (v133 z) (z 1) :=
  by simpa only [v2, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 1 2 (by decide)

theorem drv2_2 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v2 (Function.update z (2 : Fin 8) t)) (v10 z) (z 2) :=
  by simpa only [v2, v10, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_self z 2

theorem drv2_3 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v2 (Function.update z (3 : Fin 8) t)) (v133 z) (z 3) :=
  by simpa only [v2, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 3 2 (by decide)

theorem drv2_4 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v2 (Function.update z (4 : Fin 8) t)) (v133 z) (z 4) :=
  by simpa only [v2, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 4 2 (by decide)

theorem drv3_0 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v3 (Function.update z (0 : Fin 8) t)) (v133 z) (z 0) :=
  by simpa only [v3, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 0 3 (by decide)

theorem drv3_1 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v3 (Function.update z (1 : Fin 8) t)) (v133 z) (z 1) :=
  by simpa only [v3, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 1 3 (by decide)

theorem drv3_2 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v3 (Function.update z (2 : Fin 8) t)) (v133 z) (z 2) :=
  by simpa only [v3, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 2 3 (by decide)

theorem drv3_3 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v3 (Function.update z (3 : Fin 8) t)) (v10 z) (z 3) :=
  by simpa only [v3, v10, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_self z 3

theorem drv3_4 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v3 (Function.update z (4 : Fin 8) t)) (v133 z) (z 4) :=
  by simpa only [v3, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 4 3 (by decide)

theorem drv4_0 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v4 (Function.update z (0 : Fin 8) t)) (v133 z) (z 0) :=
  by simpa only [v4, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 0 4 (by decide)

theorem drv4_1 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v4 (Function.update z (1 : Fin 8) t)) (v133 z) (z 1) :=
  by simpa only [v4, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 1 4 (by decide)

theorem drv4_2 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v4 (Function.update z (2 : Fin 8) t)) (v133 z) (z 2) :=
  by simpa only [v4, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 2 4 (by decide)

end DiskCovering.N27.Upper.StressChart.Circuit
