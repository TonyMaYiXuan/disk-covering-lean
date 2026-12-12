module

public import DiskCovering.N27.Root.CircuitDerivatives.Part00

@[expose] public section

section
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace DiskCovering.N27.Root.CircuitDerivatives.Circuit
open CircuitRanges.Circuit
open CircuitBounds.Circuit
open DiskCovering.N27.Root.Circuit
open scoped Exact.Interval.ArithmeticDAG

arithmetic_dag_derivatives n drv bnd b (z : Vector) (hz : InBox z)
  at z directions [
 t => Function.update z (0 : Fin 8) t at z 0 inputs [(update_input_self z 0), (update_input_other z 0 1 (of_decide_eq_true rfl)), (update_input_other z 0 2 (of_decide_eq_true rfl)), (update_input_other z 0 3 (of_decide_eq_true rfl)), (update_input_other z 0 4 (of_decide_eq_true rfl)), (update_input_other z 0 5 (of_decide_eq_true rfl)), (update_input_other z 0 6 (of_decide_eq_true rfl)), (update_input_other z 0 7 (of_decide_eq_true rfl))],
 t => Function.update z (1 : Fin 8) t at z 1 inputs [(update_input_other z 1 0 (of_decide_eq_true rfl)), (update_input_self z 1), (update_input_other z 1 2 (of_decide_eq_true rfl)), (update_input_other z 1 3 (of_decide_eq_true rfl)), (update_input_other z 1 4 (of_decide_eq_true rfl)), (update_input_other z 1 5 (of_decide_eq_true rfl)), (update_input_other z 1 6 (of_decide_eq_true rfl)), (update_input_other z 1 7 (of_decide_eq_true rfl))],
 t => Function.update z (2 : Fin 8) t at z 2 inputs [(update_input_other z 2 0 (of_decide_eq_true rfl)), (update_input_other z 2 1 (of_decide_eq_true rfl)), (update_input_self z 2), (update_input_other z 2 3 (of_decide_eq_true rfl)), (update_input_other z 2 4 (of_decide_eq_true rfl)), (update_input_other z 2 5 (of_decide_eq_true rfl)), (update_input_other z 2 6 (of_decide_eq_true rfl)), (update_input_other z 2 7 (of_decide_eq_true rfl))],
 t => Function.update z (3 : Fin 8) t at z 3 inputs [(update_input_other z 3 0 (of_decide_eq_true rfl)), (update_input_other z 3 1 (of_decide_eq_true rfl)), (update_input_other z 3 2 (of_decide_eq_true rfl)), (update_input_self z 3), (update_input_other z 3 4 (of_decide_eq_true rfl)), (update_input_other z 3 5 (of_decide_eq_true rfl)), (update_input_other z 3 6 (of_decide_eq_true rfl)), (update_input_other z 3 7 (of_decide_eq_true rfl))],
 t => Function.update z (4 : Fin 8) t at z 4 inputs [(update_input_other z 4 0 (of_decide_eq_true rfl)), (update_input_other z 4 1 (of_decide_eq_true rfl)), (update_input_other z 4 2 (of_decide_eq_true rfl)), (update_input_other z 4 3 (of_decide_eq_true rfl)), (update_input_self z 4), (update_input_other z 4 5 (of_decide_eq_true rfl)), (update_input_other z 4 6 (of_decide_eq_true rfl)), (update_input_other z 4 7 (of_decide_eq_true rfl))],
 t => Function.update z (5 : Fin 8) t at z 5 inputs [(update_input_other z 5 0 (of_decide_eq_true rfl)), (update_input_other z 5 1 (of_decide_eq_true rfl)), (update_input_other z 5 2 (of_decide_eq_true rfl)), (update_input_other z 5 3 (of_decide_eq_true rfl)), (update_input_other z 5 4 (of_decide_eq_true rfl)), (update_input_self z 5), (update_input_other z 5 6 (of_decide_eq_true rfl)), (update_input_other z 5 7 (of_decide_eq_true rfl))],
 t => Function.update z (6 : Fin 8) t at z 6 inputs [(update_input_other z 6 0 (of_decide_eq_true rfl)), (update_input_other z 6 1 (of_decide_eq_true rfl)), (update_input_other z 6 2 (of_decide_eq_true rfl)), (update_input_other z 6 3 (of_decide_eq_true rfl)), (update_input_other z 6 4 (of_decide_eq_true rfl)), (update_input_other z 6 5 (of_decide_eq_true rfl)), (update_input_self z 6), (update_input_other z 6 7 (of_decide_eq_true rfl))],
 t => Function.update z (7 : Fin 8) t at z 7 inputs [(update_input_other z 7 0 (of_decide_eq_true rfl)), (update_input_other z 7 1 (of_decide_eq_true rfl)), (update_input_other z 7 2 (of_decide_eq_true rfl)), (update_input_other z 7 3 (of_decide_eq_true rfl)), (update_input_other z 7 4 (of_decide_eq_true rfl)), (update_input_other z 7 5 (of_decide_eq_true rfl)), (update_input_other z 7 6 (of_decide_eq_true rfl)), (update_input_self z 7)]
  ]
  nodes [(768,0,3955), (768,1,4080), (768,2,4172), (768,3,4305), (768,4,4305), (768,5,4305), (768,6,4305), (768,7,4305), (769,0,3956), (769,1,4081), (769,2,4173), (769,3,4306), (769,4,4306), (769,5,4306), (769,6,4306), (769,7,4306), (770,0,3957), (770,1,4082), (770,2,4174), (770,3,4307), (770,4,4307), (770,5,4307), (770,6,4307), (770,7,4307), (771,0,3958), (771,1,4083), (771,2,4175), (771,3,4308), (771,4,4308), (771,5,4308), (771,6,4308), (771,7,4308), (772,0,3960), (772,1,4085), (772,2,4177), (772,3,4310), (772,4,4418), (772,5,4310), (772,6,4310), (772,7,4310), (773,0,3961), (773,1,4086), (773,2,4178), (773,3,4311), (773,4,4419), (773,5,4311), (773,6,4311), (773,7,4311), (774,0,3962), (774,1,4087), (774,2,4179), (774,3,4312), (774,4,4420), (774,5,4312), (774,6,4312), (774,7,4312), (775,0,3963), (775,1,4088), (775,2,4180), (775,3,4313), (775,4,4421), (775,5,4313), (775,6,4313), (775,7,4313), (776,0,3965), (776,1,4090), (776,2,4182), (776,3,4315), (776,4,4423), (776,5,4491), (776,6,4491), (776,7,4491), (777,0,3966), (777,1,4091), (777,2,4183), (777,3,4316), (777,4,4424), (777,5,4492), (777,6,4492), (777,7,4492), (778,0,3968), (778,1,3968), (778,2,3968), (778,3,4319), (778,4,3968), (778,5,3968), (778,6,3968), (778,7,3968), (779,0,3970), (779,1,3970), (779,2,3970), (779,3,4321), (779,4,3970), (779,5,3970), (779,6,3970), (779,7,3970)]

arithmetic_dag_derivatives n drv bnd b (z : Vector) (hz : InBox z)
  at z directions [
 t => Function.update z (0 : Fin 8) t at z 0 inputs [(update_input_self z 0), (update_input_other z 0 1 (of_decide_eq_true rfl)), (update_input_other z 0 2 (of_decide_eq_true rfl)), (update_input_other z 0 3 (of_decide_eq_true rfl)), (update_input_other z 0 4 (of_decide_eq_true rfl)), (update_input_other z 0 5 (of_decide_eq_true rfl)), (update_input_other z 0 6 (of_decide_eq_true rfl)), (update_input_other z 0 7 (of_decide_eq_true rfl))],
 t => Function.update z (1 : Fin 8) t at z 1 inputs [(update_input_other z 1 0 (of_decide_eq_true rfl)), (update_input_self z 1), (update_input_other z 1 2 (of_decide_eq_true rfl)), (update_input_other z 1 3 (of_decide_eq_true rfl)), (update_input_other z 1 4 (of_decide_eq_true rfl)), (update_input_other z 1 5 (of_decide_eq_true rfl)), (update_input_other z 1 6 (of_decide_eq_true rfl)), (update_input_other z 1 7 (of_decide_eq_true rfl))],
 t => Function.update z (2 : Fin 8) t at z 2 inputs [(update_input_other z 2 0 (of_decide_eq_true rfl)), (update_input_other z 2 1 (of_decide_eq_true rfl)), (update_input_self z 2), (update_input_other z 2 3 (of_decide_eq_true rfl)), (update_input_other z 2 4 (of_decide_eq_true rfl)), (update_input_other z 2 5 (of_decide_eq_true rfl)), (update_input_other z 2 6 (of_decide_eq_true rfl)), (update_input_other z 2 7 (of_decide_eq_true rfl))],
 t => Function.update z (3 : Fin 8) t at z 3 inputs [(update_input_other z 3 0 (of_decide_eq_true rfl)), (update_input_other z 3 1 (of_decide_eq_true rfl)), (update_input_other z 3 2 (of_decide_eq_true rfl)), (update_input_self z 3), (update_input_other z 3 4 (of_decide_eq_true rfl)), (update_input_other z 3 5 (of_decide_eq_true rfl)), (update_input_other z 3 6 (of_decide_eq_true rfl)), (update_input_other z 3 7 (of_decide_eq_true rfl))],
 t => Function.update z (4 : Fin 8) t at z 4 inputs [(update_input_other z 4 0 (of_decide_eq_true rfl)), (update_input_other z 4 1 (of_decide_eq_true rfl)), (update_input_other z 4 2 (of_decide_eq_true rfl)), (update_input_other z 4 3 (of_decide_eq_true rfl)), (update_input_self z 4), (update_input_other z 4 5 (of_decide_eq_true rfl)), (update_input_other z 4 6 (of_decide_eq_true rfl)), (update_input_other z 4 7 (of_decide_eq_true rfl))],
 t => Function.update z (5 : Fin 8) t at z 5 inputs [(update_input_other z 5 0 (of_decide_eq_true rfl)), (update_input_other z 5 1 (of_decide_eq_true rfl)), (update_input_other z 5 2 (of_decide_eq_true rfl)), (update_input_other z 5 3 (of_decide_eq_true rfl)), (update_input_other z 5 4 (of_decide_eq_true rfl)), (update_input_self z 5), (update_input_other z 5 6 (of_decide_eq_true rfl)), (update_input_other z 5 7 (of_decide_eq_true rfl))],
 t => Function.update z (6 : Fin 8) t at z 6 inputs [(update_input_other z 6 0 (of_decide_eq_true rfl)), (update_input_other z 6 1 (of_decide_eq_true rfl)), (update_input_other z 6 2 (of_decide_eq_true rfl)), (update_input_other z 6 3 (of_decide_eq_true rfl)), (update_input_other z 6 4 (of_decide_eq_true rfl)), (update_input_other z 6 5 (of_decide_eq_true rfl)), (update_input_self z 6), (update_input_other z 6 7 (of_decide_eq_true rfl))],
 t => Function.update z (7 : Fin 8) t at z 7 inputs [(update_input_other z 7 0 (of_decide_eq_true rfl)), (update_input_other z 7 1 (of_decide_eq_true rfl)), (update_input_other z 7 2 (of_decide_eq_true rfl)), (update_input_other z 7 3 (of_decide_eq_true rfl)), (update_input_other z 7 4 (of_decide_eq_true rfl)), (update_input_other z 7 5 (of_decide_eq_true rfl)), (update_input_other z 7 6 (of_decide_eq_true rfl)), (update_input_self z 7)]
  ]
  nodes [(780,0,3971), (780,1,3971), (780,2,3971), (780,3,4322), (780,4,3971), (780,5,3971), (780,6,3971), (780,7,3971), (781,0,3973), (781,1,3973), (781,2,3973), (781,3,4325), (781,4,3973), (781,5,3973), (781,6,3973), (781,7,3973), (782,0,3975), (782,1,3975), (782,2,3975), (782,3,4327), (782,4,3975), (782,5,3975), (782,6,3975), (782,7,3975), (783,0,3976), (783,1,3976), (783,2,3976), (783,3,4328), (783,4,3976), (783,5,3976), (783,6,3976), (783,7,3976), (784,0,3977), (784,1,3977), (784,2,3977), (784,3,4329), (784,4,3977), (784,5,3977), (784,6,3977), (784,7,3977), (785,0,3978), (785,1,3978), (785,2,3978), (785,3,4330), (785,4,3978), (785,5,3978), (785,6,3978), (785,7,3978), (786,0,3980), (786,1,3980), (786,2,3980), (786,3,4332), (786,4,4427), (786,5,3980), (786,6,3980), (786,7,3980), (787,0,3981), (787,1,3981), (787,2,3981), (787,3,4333), (787,4,4428), (787,5,3981), (787,6,3981), (787,7,3981), (788,0,3982), (788,1,3982), (788,2,3982), (788,3,4334), (788,4,4429), (788,5,3982), (788,6,3982), (788,7,3982), (789,0,3984), (789,1,4092), (789,2,4184), (789,3,4337), (789,4,4431), (789,5,4493), (789,6,4493), (789,7,4493), (790,0,3986), (790,1,4094), (790,2,4186), (790,3,4339), (790,4,4433), (790,5,4494), (790,6,4494), (790,7,4494), (791,0,3987), (791,1,4095), (791,2,4187), (791,3,4340), (791,4,4434), (791,5,4495), (791,6,4495), (791,7,4495)]

arithmetic_dag_derivatives n drv bnd b (z : Vector) (hz : InBox z)
  at z directions [
 t => Function.update z (0 : Fin 8) t at z 0 inputs [(update_input_self z 0), (update_input_other z 0 1 (of_decide_eq_true rfl)), (update_input_other z 0 2 (of_decide_eq_true rfl)), (update_input_other z 0 3 (of_decide_eq_true rfl)), (update_input_other z 0 4 (of_decide_eq_true rfl)), (update_input_other z 0 5 (of_decide_eq_true rfl)), (update_input_other z 0 6 (of_decide_eq_true rfl)), (update_input_other z 0 7 (of_decide_eq_true rfl))],
 t => Function.update z (1 : Fin 8) t at z 1 inputs [(update_input_other z 1 0 (of_decide_eq_true rfl)), (update_input_self z 1), (update_input_other z 1 2 (of_decide_eq_true rfl)), (update_input_other z 1 3 (of_decide_eq_true rfl)), (update_input_other z 1 4 (of_decide_eq_true rfl)), (update_input_other z 1 5 (of_decide_eq_true rfl)), (update_input_other z 1 6 (of_decide_eq_true rfl)), (update_input_other z 1 7 (of_decide_eq_true rfl))],
 t => Function.update z (2 : Fin 8) t at z 2 inputs [(update_input_other z 2 0 (of_decide_eq_true rfl)), (update_input_other z 2 1 (of_decide_eq_true rfl)), (update_input_self z 2), (update_input_other z 2 3 (of_decide_eq_true rfl)), (update_input_other z 2 4 (of_decide_eq_true rfl)), (update_input_other z 2 5 (of_decide_eq_true rfl)), (update_input_other z 2 6 (of_decide_eq_true rfl)), (update_input_other z 2 7 (of_decide_eq_true rfl))],
 t => Function.update z (3 : Fin 8) t at z 3 inputs [(update_input_other z 3 0 (of_decide_eq_true rfl)), (update_input_other z 3 1 (of_decide_eq_true rfl)), (update_input_other z 3 2 (of_decide_eq_true rfl)), (update_input_self z 3), (update_input_other z 3 4 (of_decide_eq_true rfl)), (update_input_other z 3 5 (of_decide_eq_true rfl)), (update_input_other z 3 6 (of_decide_eq_true rfl)), (update_input_other z 3 7 (of_decide_eq_true rfl))],
 t => Function.update z (4 : Fin 8) t at z 4 inputs [(update_input_other z 4 0 (of_decide_eq_true rfl)), (update_input_other z 4 1 (of_decide_eq_true rfl)), (update_input_other z 4 2 (of_decide_eq_true rfl)), (update_input_other z 4 3 (of_decide_eq_true rfl)), (update_input_self z 4), (update_input_other z 4 5 (of_decide_eq_true rfl)), (update_input_other z 4 6 (of_decide_eq_true rfl)), (update_input_other z 4 7 (of_decide_eq_true rfl))],
 t => Function.update z (5 : Fin 8) t at z 5 inputs [(update_input_other z 5 0 (of_decide_eq_true rfl)), (update_input_other z 5 1 (of_decide_eq_true rfl)), (update_input_other z 5 2 (of_decide_eq_true rfl)), (update_input_other z 5 3 (of_decide_eq_true rfl)), (update_input_other z 5 4 (of_decide_eq_true rfl)), (update_input_self z 5), (update_input_other z 5 6 (of_decide_eq_true rfl)), (update_input_other z 5 7 (of_decide_eq_true rfl))],
 t => Function.update z (6 : Fin 8) t at z 6 inputs [(update_input_other z 6 0 (of_decide_eq_true rfl)), (update_input_other z 6 1 (of_decide_eq_true rfl)), (update_input_other z 6 2 (of_decide_eq_true rfl)), (update_input_other z 6 3 (of_decide_eq_true rfl)), (update_input_other z 6 4 (of_decide_eq_true rfl)), (update_input_other z 6 5 (of_decide_eq_true rfl)), (update_input_self z 6), (update_input_other z 6 7 (of_decide_eq_true rfl))],
 t => Function.update z (7 : Fin 8) t at z 7 inputs [(update_input_other z 7 0 (of_decide_eq_true rfl)), (update_input_other z 7 1 (of_decide_eq_true rfl)), (update_input_other z 7 2 (of_decide_eq_true rfl)), (update_input_other z 7 3 (of_decide_eq_true rfl)), (update_input_other z 7 4 (of_decide_eq_true rfl)), (update_input_other z 7 5 (of_decide_eq_true rfl)), (update_input_other z 7 6 (of_decide_eq_true rfl)), (update_input_self z 7)]
  ]
  nodes [(792,0,3989), (792,1,3989), (792,2,3989), (792,3,4342), (792,4,4436), (792,5,3989), (792,6,3989), (792,7,3989), (793,0,3990), (793,1,3990), (793,2,3990), (793,3,4343), (793,4,4437), (793,5,3990), (793,6,3990), (793,7,3990), (794,0,3992), (794,1,3992), (794,2,3992), (794,3,4346), (794,4,4440), (794,5,3992), (794,6,3992), (794,7,3992), (795,0,3994), (795,1,3994), (795,2,3994), (795,3,4348), (795,4,4443), (795,5,3994), (795,6,3994), (795,7,3994), (796,0,3995), (796,1,3995), (796,2,3995), (796,3,4349), (796,4,4444), (796,5,3995), (796,6,3995), (796,7,3995), (797,0,3996), (797,1,3996), (797,2,3996), (797,3,4350), (797,4,4445), (797,5,3996), (797,6,3996), (797,7,3996), (798,0,3998), (798,1,3998), (798,2,3998), (798,3,4352), (798,4,4447), (798,5,3998), (798,6,3998), (798,7,3998), (799,0,3999), (799,1,3999), (799,2,3999), (799,3,4353), (799,4,4448), (799,5,3999), (799,6,3999), (799,7,3999), (800,0,4001), (800,1,4001), (800,2,4001), (800,3,4355), (800,4,4450), (800,5,4001), (800,6,4001), (800,7,4001), (801,0,4002), (801,1,4002), (801,2,4002), (801,3,4356), (801,4,4451), (801,5,4002), (801,6,4002), (801,7,4002), (802,0,4004), (802,1,4096), (802,2,4188), (802,3,4359), (802,4,4453), (802,5,4496), (802,6,4496), (802,7,4496), (803,0,4006), (803,1,4098), (803,2,4190), (803,3,4361), (803,4,4455), (803,5,4497), (803,6,4497), (803,7,4497)]

arithmetic_dag_derivatives n drv bnd b (z : Vector) (hz : InBox z)
  at z directions [
 t => Function.update z (0 : Fin 8) t at z 0 inputs [(update_input_self z 0), (update_input_other z 0 1 (of_decide_eq_true rfl)), (update_input_other z 0 2 (of_decide_eq_true rfl)), (update_input_other z 0 3 (of_decide_eq_true rfl)), (update_input_other z 0 4 (of_decide_eq_true rfl)), (update_input_other z 0 5 (of_decide_eq_true rfl)), (update_input_other z 0 6 (of_decide_eq_true rfl)), (update_input_other z 0 7 (of_decide_eq_true rfl))],
 t => Function.update z (1 : Fin 8) t at z 1 inputs [(update_input_other z 1 0 (of_decide_eq_true rfl)), (update_input_self z 1), (update_input_other z 1 2 (of_decide_eq_true rfl)), (update_input_other z 1 3 (of_decide_eq_true rfl)), (update_input_other z 1 4 (of_decide_eq_true rfl)), (update_input_other z 1 5 (of_decide_eq_true rfl)), (update_input_other z 1 6 (of_decide_eq_true rfl)), (update_input_other z 1 7 (of_decide_eq_true rfl))],
 t => Function.update z (2 : Fin 8) t at z 2 inputs [(update_input_other z 2 0 (of_decide_eq_true rfl)), (update_input_other z 2 1 (of_decide_eq_true rfl)), (update_input_self z 2), (update_input_other z 2 3 (of_decide_eq_true rfl)), (update_input_other z 2 4 (of_decide_eq_true rfl)), (update_input_other z 2 5 (of_decide_eq_true rfl)), (update_input_other z 2 6 (of_decide_eq_true rfl)), (update_input_other z 2 7 (of_decide_eq_true rfl))],
 t => Function.update z (3 : Fin 8) t at z 3 inputs [(update_input_other z 3 0 (of_decide_eq_true rfl)), (update_input_other z 3 1 (of_decide_eq_true rfl)), (update_input_other z 3 2 (of_decide_eq_true rfl)), (update_input_self z 3), (update_input_other z 3 4 (of_decide_eq_true rfl)), (update_input_other z 3 5 (of_decide_eq_true rfl)), (update_input_other z 3 6 (of_decide_eq_true rfl)), (update_input_other z 3 7 (of_decide_eq_true rfl))],
 t => Function.update z (4 : Fin 8) t at z 4 inputs [(update_input_other z 4 0 (of_decide_eq_true rfl)), (update_input_other z 4 1 (of_decide_eq_true rfl)), (update_input_other z 4 2 (of_decide_eq_true rfl)), (update_input_other z 4 3 (of_decide_eq_true rfl)), (update_input_self z 4), (update_input_other z 4 5 (of_decide_eq_true rfl)), (update_input_other z 4 6 (of_decide_eq_true rfl)), (update_input_other z 4 7 (of_decide_eq_true rfl))],
 t => Function.update z (5 : Fin 8) t at z 5 inputs [(update_input_other z 5 0 (of_decide_eq_true rfl)), (update_input_other z 5 1 (of_decide_eq_true rfl)), (update_input_other z 5 2 (of_decide_eq_true rfl)), (update_input_other z 5 3 (of_decide_eq_true rfl)), (update_input_other z 5 4 (of_decide_eq_true rfl)), (update_input_self z 5), (update_input_other z 5 6 (of_decide_eq_true rfl)), (update_input_other z 5 7 (of_decide_eq_true rfl))],
 t => Function.update z (6 : Fin 8) t at z 6 inputs [(update_input_other z 6 0 (of_decide_eq_true rfl)), (update_input_other z 6 1 (of_decide_eq_true rfl)), (update_input_other z 6 2 (of_decide_eq_true rfl)), (update_input_other z 6 3 (of_decide_eq_true rfl)), (update_input_other z 6 4 (of_decide_eq_true rfl)), (update_input_other z 6 5 (of_decide_eq_true rfl)), (update_input_self z 6), (update_input_other z 6 7 (of_decide_eq_true rfl))],
 t => Function.update z (7 : Fin 8) t at z 7 inputs [(update_input_other z 7 0 (of_decide_eq_true rfl)), (update_input_other z 7 1 (of_decide_eq_true rfl)), (update_input_other z 7 2 (of_decide_eq_true rfl)), (update_input_other z 7 3 (of_decide_eq_true rfl)), (update_input_other z 7 4 (of_decide_eq_true rfl)), (update_input_other z 7 5 (of_decide_eq_true rfl)), (update_input_other z 7 6 (of_decide_eq_true rfl)), (update_input_self z 7)]
  ]
  nodes [(804,0,4007), (804,1,4099), (804,2,4191), (804,3,4362), (804,4,4456), (804,5,4498), (804,6,4498), (804,7,4498), (805,0,4008), (805,1,4100), (805,2,4192), (805,3,4363), (805,4,4457), (805,5,4499), (805,6,4499), (805,7,4499), (806,0,4010), (806,1,4101), (806,2,4193), (806,3,4365), (806,4,4459), (806,5,4193), (806,6,4193), (806,7,4193), (807,0,4011), (807,1,4102), (807,2,4194), (807,3,4366), (807,4,4460), (807,5,4194), (807,6,4194), (807,7,4194), (808,0,4013), (808,1,4103), (808,2,4195), (808,3,4368), (808,4,4462), (808,5,4195), (808,6,4195), (808,7,4195), (809,0,4014), (809,1,4104), (809,2,4196), (809,3,4369), (809,4,4463), (809,5,4196), (809,6,4196), (809,7,4196), (810,0,4015), (810,1,4105), (810,2,4197), (810,3,4370), (810,4,4464), (810,5,4197), (810,6,4197), (810,7,4197), (811,0,4016), (811,1,4106), (811,2,4198), (811,3,4371), (811,4,4465), (811,5,4198), (811,6,4198), (811,7,4198), (812,0,4017), (812,1,4107), (812,2,4199), (812,3,4372), (812,4,4466), (812,5,4500), (812,6,4500), (812,7,4500), (813,0,4019), (813,1,4109), (813,2,4201), (813,3,4374), (813,4,4468), (813,5,4502), (813,6,4502), (813,7,4502), (814,0,4020), (814,1,4110), (814,2,4202), (814,3,4375), (814,4,4469), (814,5,4503), (814,6,4503), (814,7,4503), (815,0,4021), (815,1,4111), (815,2,4203), (815,3,4376), (815,4,4470), (815,5,4504), (815,6,4504), (815,7,4504)]

arithmetic_dag_derivatives n drv bnd b (z : Vector) (hz : InBox z)
  at z directions [
 t => Function.update z (0 : Fin 8) t at z 0 inputs [(update_input_self z 0), (update_input_other z 0 1 (of_decide_eq_true rfl)), (update_input_other z 0 2 (of_decide_eq_true rfl)), (update_input_other z 0 3 (of_decide_eq_true rfl)), (update_input_other z 0 4 (of_decide_eq_true rfl)), (update_input_other z 0 5 (of_decide_eq_true rfl)), (update_input_other z 0 6 (of_decide_eq_true rfl)), (update_input_other z 0 7 (of_decide_eq_true rfl))],
 t => Function.update z (1 : Fin 8) t at z 1 inputs [(update_input_other z 1 0 (of_decide_eq_true rfl)), (update_input_self z 1), (update_input_other z 1 2 (of_decide_eq_true rfl)), (update_input_other z 1 3 (of_decide_eq_true rfl)), (update_input_other z 1 4 (of_decide_eq_true rfl)), (update_input_other z 1 5 (of_decide_eq_true rfl)), (update_input_other z 1 6 (of_decide_eq_true rfl)), (update_input_other z 1 7 (of_decide_eq_true rfl))],
 t => Function.update z (2 : Fin 8) t at z 2 inputs [(update_input_other z 2 0 (of_decide_eq_true rfl)), (update_input_other z 2 1 (of_decide_eq_true rfl)), (update_input_self z 2), (update_input_other z 2 3 (of_decide_eq_true rfl)), (update_input_other z 2 4 (of_decide_eq_true rfl)), (update_input_other z 2 5 (of_decide_eq_true rfl)), (update_input_other z 2 6 (of_decide_eq_true rfl)), (update_input_other z 2 7 (of_decide_eq_true rfl))],
 t => Function.update z (3 : Fin 8) t at z 3 inputs [(update_input_other z 3 0 (of_decide_eq_true rfl)), (update_input_other z 3 1 (of_decide_eq_true rfl)), (update_input_other z 3 2 (of_decide_eq_true rfl)), (update_input_self z 3), (update_input_other z 3 4 (of_decide_eq_true rfl)), (update_input_other z 3 5 (of_decide_eq_true rfl)), (update_input_other z 3 6 (of_decide_eq_true rfl)), (update_input_other z 3 7 (of_decide_eq_true rfl))],
 t => Function.update z (4 : Fin 8) t at z 4 inputs [(update_input_other z 4 0 (of_decide_eq_true rfl)), (update_input_other z 4 1 (of_decide_eq_true rfl)), (update_input_other z 4 2 (of_decide_eq_true rfl)), (update_input_other z 4 3 (of_decide_eq_true rfl)), (update_input_self z 4), (update_input_other z 4 5 (of_decide_eq_true rfl)), (update_input_other z 4 6 (of_decide_eq_true rfl)), (update_input_other z 4 7 (of_decide_eq_true rfl))],
 t => Function.update z (5 : Fin 8) t at z 5 inputs [(update_input_other z 5 0 (of_decide_eq_true rfl)), (update_input_other z 5 1 (of_decide_eq_true rfl)), (update_input_other z 5 2 (of_decide_eq_true rfl)), (update_input_other z 5 3 (of_decide_eq_true rfl)), (update_input_other z 5 4 (of_decide_eq_true rfl)), (update_input_self z 5), (update_input_other z 5 6 (of_decide_eq_true rfl)), (update_input_other z 5 7 (of_decide_eq_true rfl))],
 t => Function.update z (6 : Fin 8) t at z 6 inputs [(update_input_other z 6 0 (of_decide_eq_true rfl)), (update_input_other z 6 1 (of_decide_eq_true rfl)), (update_input_other z 6 2 (of_decide_eq_true rfl)), (update_input_other z 6 3 (of_decide_eq_true rfl)), (update_input_other z 6 4 (of_decide_eq_true rfl)), (update_input_other z 6 5 (of_decide_eq_true rfl)), (update_input_self z 6), (update_input_other z 6 7 (of_decide_eq_true rfl))],
 t => Function.update z (7 : Fin 8) t at z 7 inputs [(update_input_other z 7 0 (of_decide_eq_true rfl)), (update_input_other z 7 1 (of_decide_eq_true rfl)), (update_input_other z 7 2 (of_decide_eq_true rfl)), (update_input_other z 7 3 (of_decide_eq_true rfl)), (update_input_other z 7 4 (of_decide_eq_true rfl)), (update_input_other z 7 5 (of_decide_eq_true rfl)), (update_input_other z 7 6 (of_decide_eq_true rfl)), (update_input_self z 7)]
  ]
  nodes [(816,0,4023), (816,1,4113), (816,2,4205), (816,3,4378), (816,4,4378), (816,5,4378), (816,6,4378), (816,7,4378), (817,0,4024), (817,1,4114), (817,2,4206), (817,3,4379), (817,4,4379), (817,5,4379), (817,6,4379), (817,7,4379), (818,0,4025), (818,1,4115), (818,2,4207), (818,3,4380), (818,4,4380), (818,5,4380), (818,6,4380), (818,7,4380), (819,0,4026), (819,1,4116), (819,2,4208), (819,3,4381), (819,4,4381), (819,5,4381), (819,6,4381), (819,7,4381), (820,0,4028), (820,1,4118), (820,2,4210), (820,3,4384), (820,4,4473), (820,5,4506), (820,6,4506), (820,7,4506), (821,0,4030), (821,1,4120), (821,2,4212), (821,3,4386), (821,4,4475), (821,5,4508), (821,6,4508), (821,7,4508), (822,0,4031), (822,1,4121), (822,2,4213), (822,3,4387), (822,4,4476), (822,5,4509), (822,6,4509), (822,7,4509), (823,0,4032), (823,1,4122), (823,2,4214), (823,3,4388), (823,4,4477), (823,5,4510), (823,6,4510), (823,7,4510), (824,0,4034), (824,1,4124), (824,2,4216), (824,3,4390), (824,4,4479), (824,5,4512), (824,6,4512), (824,7,4512), (825,0,4035), (825,1,4125), (825,2,4217), (825,3,4391), (825,4,4480), (825,5,4513), (825,6,4513), (825,7,4513), (826,0,4036), (826,1,4126), (826,2,4218), (826,3,4392), (826,4,4481), (826,5,4514), (826,6,4514), (826,7,4514), (827,0,4038), (827,1,4128), (827,2,4220), (827,3,4394), (827,4,4483), (827,5,4516), (827,6,4516), (827,7,4526)]

arithmetic_dag_derivatives n drv bnd b (z : Vector) (hz : InBox z)
  at z directions [
 t => Function.update z (0 : Fin 8) t at z 0 inputs [(update_input_self z 0), (update_input_other z 0 1 (of_decide_eq_true rfl)), (update_input_other z 0 2 (of_decide_eq_true rfl)), (update_input_other z 0 3 (of_decide_eq_true rfl)), (update_input_other z 0 4 (of_decide_eq_true rfl)), (update_input_other z 0 5 (of_decide_eq_true rfl)), (update_input_other z 0 6 (of_decide_eq_true rfl)), (update_input_other z 0 7 (of_decide_eq_true rfl))],
 t => Function.update z (1 : Fin 8) t at z 1 inputs [(update_input_other z 1 0 (of_decide_eq_true rfl)), (update_input_self z 1), (update_input_other z 1 2 (of_decide_eq_true rfl)), (update_input_other z 1 3 (of_decide_eq_true rfl)), (update_input_other z 1 4 (of_decide_eq_true rfl)), (update_input_other z 1 5 (of_decide_eq_true rfl)), (update_input_other z 1 6 (of_decide_eq_true rfl)), (update_input_other z 1 7 (of_decide_eq_true rfl))],
 t => Function.update z (2 : Fin 8) t at z 2 inputs [(update_input_other z 2 0 (of_decide_eq_true rfl)), (update_input_other z 2 1 (of_decide_eq_true rfl)), (update_input_self z 2), (update_input_other z 2 3 (of_decide_eq_true rfl)), (update_input_other z 2 4 (of_decide_eq_true rfl)), (update_input_other z 2 5 (of_decide_eq_true rfl)), (update_input_other z 2 6 (of_decide_eq_true rfl)), (update_input_other z 2 7 (of_decide_eq_true rfl))],
 t => Function.update z (3 : Fin 8) t at z 3 inputs [(update_input_other z 3 0 (of_decide_eq_true rfl)), (update_input_other z 3 1 (of_decide_eq_true rfl)), (update_input_other z 3 2 (of_decide_eq_true rfl)), (update_input_self z 3), (update_input_other z 3 4 (of_decide_eq_true rfl)), (update_input_other z 3 5 (of_decide_eq_true rfl)), (update_input_other z 3 6 (of_decide_eq_true rfl)), (update_input_other z 3 7 (of_decide_eq_true rfl))],
 t => Function.update z (4 : Fin 8) t at z 4 inputs [(update_input_other z 4 0 (of_decide_eq_true rfl)), (update_input_other z 4 1 (of_decide_eq_true rfl)), (update_input_other z 4 2 (of_decide_eq_true rfl)), (update_input_other z 4 3 (of_decide_eq_true rfl)), (update_input_self z 4), (update_input_other z 4 5 (of_decide_eq_true rfl)), (update_input_other z 4 6 (of_decide_eq_true rfl)), (update_input_other z 4 7 (of_decide_eq_true rfl))],
 t => Function.update z (5 : Fin 8) t at z 5 inputs [(update_input_other z 5 0 (of_decide_eq_true rfl)), (update_input_other z 5 1 (of_decide_eq_true rfl)), (update_input_other z 5 2 (of_decide_eq_true rfl)), (update_input_other z 5 3 (of_decide_eq_true rfl)), (update_input_other z 5 4 (of_decide_eq_true rfl)), (update_input_self z 5), (update_input_other z 5 6 (of_decide_eq_true rfl)), (update_input_other z 5 7 (of_decide_eq_true rfl))],
 t => Function.update z (6 : Fin 8) t at z 6 inputs [(update_input_other z 6 0 (of_decide_eq_true rfl)), (update_input_other z 6 1 (of_decide_eq_true rfl)), (update_input_other z 6 2 (of_decide_eq_true rfl)), (update_input_other z 6 3 (of_decide_eq_true rfl)), (update_input_other z 6 4 (of_decide_eq_true rfl)), (update_input_other z 6 5 (of_decide_eq_true rfl)), (update_input_self z 6), (update_input_other z 6 7 (of_decide_eq_true rfl))],
 t => Function.update z (7 : Fin 8) t at z 7 inputs [(update_input_other z 7 0 (of_decide_eq_true rfl)), (update_input_other z 7 1 (of_decide_eq_true rfl)), (update_input_other z 7 2 (of_decide_eq_true rfl)), (update_input_other z 7 3 (of_decide_eq_true rfl)), (update_input_other z 7 4 (of_decide_eq_true rfl)), (update_input_other z 7 5 (of_decide_eq_true rfl)), (update_input_other z 7 6 (of_decide_eq_true rfl)), (update_input_self z 7)]
  ]
  nodes [(828,0,4039), (828,1,4129), (828,2,4221), (828,3,4395), (828,4,4484), (828,5,4517), (828,6,4522), (828,7,4527), (829,0,4040), (829,1,4130), (829,2,4222), (829,3,4396), (829,4,4485), (829,5,4518), (829,6,4523), (829,7,4528), (830,0,4530), (830,1,4530), (830,2,4530), (830,3,4530), (830,4,4802), (830,5,4530), (830,6,4530), (830,7,4530), (831,0,4532), (831,1,4632), (831,2,4681), (831,3,4730), (831,4,4804), (831,5,4632), (831,6,4632), (831,7,4632), (832,0,4533), (832,1,4633), (832,2,4682), (832,3,4731), (832,4,4805), (832,5,4633), (832,6,4633), (832,7,4633), (833,0,4534), (833,1,4634), (833,2,4683), (833,3,4732), (833,4,4806), (833,5,4634), (833,6,4634), (833,7,4634), (834,0,4535), (834,1,4535), (834,2,4535), (834,3,4535), (834,4,4807), (834,5,4535), (834,6,4535), (834,7,4535), (835,0,4536), (835,1,4536), (835,2,4536), (835,3,4536), (835,4,4808), (835,5,4536), (835,6,4536), (835,7,4536), (836,0,4537), (836,1,4537), (836,2,4537), (836,3,4537), (836,4,4809), (836,5,4537), (836,6,4537), (836,7,4537), (837,0,4539), (837,1,4635), (837,2,4684), (837,3,4733), (837,4,4811), (837,5,4635), (837,6,4635), (837,7,4635), (838,0,4540), (838,1,4636), (838,2,4685), (838,3,4734), (838,4,4812), (838,5,4636), (838,6,4636), (838,7,4636), (839,0,4541), (839,1,4637), (839,2,4686), (839,3,4735), (839,4,4813), (839,5,4637), (839,6,4637), (839,7,4637)]

arithmetic_dag_derivatives n drv bnd b (z : Vector) (hz : InBox z)
  at z directions [
 t => Function.update z (0 : Fin 8) t at z 0 inputs [(update_input_self z 0), (update_input_other z 0 1 (of_decide_eq_true rfl)), (update_input_other z 0 2 (of_decide_eq_true rfl)), (update_input_other z 0 3 (of_decide_eq_true rfl)), (update_input_other z 0 4 (of_decide_eq_true rfl)), (update_input_other z 0 5 (of_decide_eq_true rfl)), (update_input_other z 0 6 (of_decide_eq_true rfl)), (update_input_other z 0 7 (of_decide_eq_true rfl))],
 t => Function.update z (1 : Fin 8) t at z 1 inputs [(update_input_other z 1 0 (of_decide_eq_true rfl)), (update_input_self z 1), (update_input_other z 1 2 (of_decide_eq_true rfl)), (update_input_other z 1 3 (of_decide_eq_true rfl)), (update_input_other z 1 4 (of_decide_eq_true rfl)), (update_input_other z 1 5 (of_decide_eq_true rfl)), (update_input_other z 1 6 (of_decide_eq_true rfl)), (update_input_other z 1 7 (of_decide_eq_true rfl))],
 t => Function.update z (2 : Fin 8) t at z 2 inputs [(update_input_other z 2 0 (of_decide_eq_true rfl)), (update_input_other z 2 1 (of_decide_eq_true rfl)), (update_input_self z 2), (update_input_other z 2 3 (of_decide_eq_true rfl)), (update_input_other z 2 4 (of_decide_eq_true rfl)), (update_input_other z 2 5 (of_decide_eq_true rfl)), (update_input_other z 2 6 (of_decide_eq_true rfl)), (update_input_other z 2 7 (of_decide_eq_true rfl))],
 t => Function.update z (3 : Fin 8) t at z 3 inputs [(update_input_other z 3 0 (of_decide_eq_true rfl)), (update_input_other z 3 1 (of_decide_eq_true rfl)), (update_input_other z 3 2 (of_decide_eq_true rfl)), (update_input_self z 3), (update_input_other z 3 4 (of_decide_eq_true rfl)), (update_input_other z 3 5 (of_decide_eq_true rfl)), (update_input_other z 3 6 (of_decide_eq_true rfl)), (update_input_other z 3 7 (of_decide_eq_true rfl))],
 t => Function.update z (4 : Fin 8) t at z 4 inputs [(update_input_other z 4 0 (of_decide_eq_true rfl)), (update_input_other z 4 1 (of_decide_eq_true rfl)), (update_input_other z 4 2 (of_decide_eq_true rfl)), (update_input_other z 4 3 (of_decide_eq_true rfl)), (update_input_self z 4), (update_input_other z 4 5 (of_decide_eq_true rfl)), (update_input_other z 4 6 (of_decide_eq_true rfl)), (update_input_other z 4 7 (of_decide_eq_true rfl))],
 t => Function.update z (5 : Fin 8) t at z 5 inputs [(update_input_other z 5 0 (of_decide_eq_true rfl)), (update_input_other z 5 1 (of_decide_eq_true rfl)), (update_input_other z 5 2 (of_decide_eq_true rfl)), (update_input_other z 5 3 (of_decide_eq_true rfl)), (update_input_other z 5 4 (of_decide_eq_true rfl)), (update_input_self z 5), (update_input_other z 5 6 (of_decide_eq_true rfl)), (update_input_other z 5 7 (of_decide_eq_true rfl))],
 t => Function.update z (6 : Fin 8) t at z 6 inputs [(update_input_other z 6 0 (of_decide_eq_true rfl)), (update_input_other z 6 1 (of_decide_eq_true rfl)), (update_input_other z 6 2 (of_decide_eq_true rfl)), (update_input_other z 6 3 (of_decide_eq_true rfl)), (update_input_other z 6 4 (of_decide_eq_true rfl)), (update_input_other z 6 5 (of_decide_eq_true rfl)), (update_input_self z 6), (update_input_other z 6 7 (of_decide_eq_true rfl))],
 t => Function.update z (7 : Fin 8) t at z 7 inputs [(update_input_other z 7 0 (of_decide_eq_true rfl)), (update_input_other z 7 1 (of_decide_eq_true rfl)), (update_input_other z 7 2 (of_decide_eq_true rfl)), (update_input_other z 7 3 (of_decide_eq_true rfl)), (update_input_other z 7 4 (of_decide_eq_true rfl)), (update_input_other z 7 5 (of_decide_eq_true rfl)), (update_input_other z 7 6 (of_decide_eq_true rfl)), (update_input_self z 7)]
  ]
  nodes [(840,0,4543), (840,1,4639), (840,2,4688), (840,3,4737), (840,4,4815), (840,5,4639), (840,6,4938), (840,7,4639), (841,0,4544), (841,1,4640), (841,2,4689), (841,3,4738), (841,4,4816), (841,5,4907), (841,6,4939), (841,7,4942), (842,0,4547), (842,1,4547), (842,2,4547), (842,3,4739), (842,4,4818), (842,5,4547), (842,6,4547), (842,7,4547), (843,0,4548), (843,1,4548), (843,2,4548), (843,3,4740), (843,4,4819), (843,5,4548), (843,6,4548), (843,7,4548), (844,0,4549), (844,1,4549), (844,2,4549), (844,3,4741), (844,4,4820), (844,5,4549), (844,6,4549), (844,7,4549), (845,0,4550), (845,1,4550), (845,2,4550), (845,3,4742), (845,4,4821), (845,5,4550), (845,6,4550), (845,7,4550), (846,0,4552), (846,1,4641), (846,2,4690), (846,3,4744), (846,4,4824), (846,5,4908), (846,6,4908), (846,7,4908), (847,0,4554), (847,1,4642), (847,2,4691), (847,3,4745), (847,4,4826), (847,5,4745), (847,6,4745), (847,7,4745), (848,0,4555), (848,1,4643), (848,2,4692), (848,3,4746), (848,4,4827), (848,5,4746), (848,6,4746), (848,7,4746), (849,0,4556), (849,1,4644), (849,2,4693), (849,3,4747), (849,4,4828), (849,5,4747), (849,6,4747), (849,7,4747), (850,0,4558), (850,1,4558), (850,2,4558), (850,3,4558), (850,4,4831), (850,5,4558), (850,6,4558), (850,7,4558), (851,0,4560), (851,1,4560), (851,2,4560), (851,3,4560), (851,4,4833), (851,5,4560), (851,6,4560), (851,7,4560)]

arithmetic_dag_derivatives n drv bnd b (z : Vector) (hz : InBox z)
  at z directions [
 t => Function.update z (0 : Fin 8) t at z 0 inputs [(update_input_self z 0), (update_input_other z 0 1 (of_decide_eq_true rfl)), (update_input_other z 0 2 (of_decide_eq_true rfl)), (update_input_other z 0 3 (of_decide_eq_true rfl)), (update_input_other z 0 4 (of_decide_eq_true rfl)), (update_input_other z 0 5 (of_decide_eq_true rfl)), (update_input_other z 0 6 (of_decide_eq_true rfl)), (update_input_other z 0 7 (of_decide_eq_true rfl))],
 t => Function.update z (1 : Fin 8) t at z 1 inputs [(update_input_other z 1 0 (of_decide_eq_true rfl)), (update_input_self z 1), (update_input_other z 1 2 (of_decide_eq_true rfl)), (update_input_other z 1 3 (of_decide_eq_true rfl)), (update_input_other z 1 4 (of_decide_eq_true rfl)), (update_input_other z 1 5 (of_decide_eq_true rfl)), (update_input_other z 1 6 (of_decide_eq_true rfl)), (update_input_other z 1 7 (of_decide_eq_true rfl))],
 t => Function.update z (2 : Fin 8) t at z 2 inputs [(update_input_other z 2 0 (of_decide_eq_true rfl)), (update_input_other z 2 1 (of_decide_eq_true rfl)), (update_input_self z 2), (update_input_other z 2 3 (of_decide_eq_true rfl)), (update_input_other z 2 4 (of_decide_eq_true rfl)), (update_input_other z 2 5 (of_decide_eq_true rfl)), (update_input_other z 2 6 (of_decide_eq_true rfl)), (update_input_other z 2 7 (of_decide_eq_true rfl))],
 t => Function.update z (3 : Fin 8) t at z 3 inputs [(update_input_other z 3 0 (of_decide_eq_true rfl)), (update_input_other z 3 1 (of_decide_eq_true rfl)), (update_input_other z 3 2 (of_decide_eq_true rfl)), (update_input_self z 3), (update_input_other z 3 4 (of_decide_eq_true rfl)), (update_input_other z 3 5 (of_decide_eq_true rfl)), (update_input_other z 3 6 (of_decide_eq_true rfl)), (update_input_other z 3 7 (of_decide_eq_true rfl))],
 t => Function.update z (4 : Fin 8) t at z 4 inputs [(update_input_other z 4 0 (of_decide_eq_true rfl)), (update_input_other z 4 1 (of_decide_eq_true rfl)), (update_input_other z 4 2 (of_decide_eq_true rfl)), (update_input_other z 4 3 (of_decide_eq_true rfl)), (update_input_self z 4), (update_input_other z 4 5 (of_decide_eq_true rfl)), (update_input_other z 4 6 (of_decide_eq_true rfl)), (update_input_other z 4 7 (of_decide_eq_true rfl))],
 t => Function.update z (5 : Fin 8) t at z 5 inputs [(update_input_other z 5 0 (of_decide_eq_true rfl)), (update_input_other z 5 1 (of_decide_eq_true rfl)), (update_input_other z 5 2 (of_decide_eq_true rfl)), (update_input_other z 5 3 (of_decide_eq_true rfl)), (update_input_other z 5 4 (of_decide_eq_true rfl)), (update_input_self z 5), (update_input_other z 5 6 (of_decide_eq_true rfl)), (update_input_other z 5 7 (of_decide_eq_true rfl))],
 t => Function.update z (6 : Fin 8) t at z 6 inputs [(update_input_other z 6 0 (of_decide_eq_true rfl)), (update_input_other z 6 1 (of_decide_eq_true rfl)), (update_input_other z 6 2 (of_decide_eq_true rfl)), (update_input_other z 6 3 (of_decide_eq_true rfl)), (update_input_other z 6 4 (of_decide_eq_true rfl)), (update_input_other z 6 5 (of_decide_eq_true rfl)), (update_input_self z 6), (update_input_other z 6 7 (of_decide_eq_true rfl))],
 t => Function.update z (7 : Fin 8) t at z 7 inputs [(update_input_other z 7 0 (of_decide_eq_true rfl)), (update_input_other z 7 1 (of_decide_eq_true rfl)), (update_input_other z 7 2 (of_decide_eq_true rfl)), (update_input_other z 7 3 (of_decide_eq_true rfl)), (update_input_other z 7 4 (of_decide_eq_true rfl)), (update_input_other z 7 5 (of_decide_eq_true rfl)), (update_input_other z 7 6 (of_decide_eq_true rfl)), (update_input_self z 7)]
  ]
  nodes [(852,0,4561), (852,1,4561), (852,2,4561), (852,3,4561), (852,4,4834), (852,5,4561), (852,6,4561), (852,7,4561), (853,0,4563), (853,1,4645), (853,2,4694), (853,3,4694), (853,4,4836), (853,5,4694), (853,6,4694), (853,7,4694), (854,0,4564), (854,1,4646), (854,2,4695), (854,3,4695), (854,4,4837), (854,5,4695), (854,6,4695), (854,7,4695), (855,0,4565), (855,1,4647), (855,2,4696), (855,3,4748), (855,4,4838), (855,5,4748), (855,6,4748), (855,7,4748), (856,0,4567), (856,1,4649), (856,2,4698), (856,3,4750), (856,4,4840), (856,5,4909), (856,6,4909), (856,7,4909), (857,0,4568), (857,1,4650), (857,2,4699), (857,3,4751), (857,4,4841), (857,5,4910), (857,6,4910), (857,7,4910), (858,0,4570), (858,1,4651), (858,2,4700), (858,3,4752), (858,4,4844), (858,5,4912), (858,6,4912), (858,7,4912), (859,0,4572), (859,1,4572), (859,2,4572), (859,3,4753), (859,4,4846), (859,5,4572), (859,6,4572), (859,7,4572), (860,0,4573), (860,1,4573), (860,2,4573), (860,3,4754), (860,4,4847), (860,5,4573), (860,6,4573), (860,7,4573), (861,0,4574), (861,1,4574), (861,2,4574), (861,3,4755), (861,4,4848), (861,5,4574), (861,6,4574), (861,7,4574), (862,0,4576), (862,1,4652), (862,2,4701), (862,3,4757), (862,4,4850), (862,5,4913), (862,6,4913), (862,7,4913), (863,0,4577), (863,1,4653), (863,2,4702), (863,3,4758), (863,4,4851), (863,5,4914), (863,6,4914), (863,7,4914)]


end DiskCovering.N27.Root.CircuitDerivatives.Circuit
end

section
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace DiskCovering.N27.Root.CircuitDerivatives.Circuit
open DiskCovering.N27.Root.Circuit (n10 n105 n107 n109 n116 n12 n1369 n139 n142 n144 n146 n147 n16 n1650 n1907 n2134 n2275 n2312 n2317 n2322 n244 n248 n2535 n263 n271 n2756 n291 n2921 n3022 n304 n3081 n3111 n3116 n3121 n323 n330 n3314 n333 n3465 n3668 n375 n3774 n380 n3833 n3863 n3868 n3873 n4 n4040 n406 n411 n4130 n415 n418 n421 n4222 n4396 n4485 n4518 n4523 n4528 n4537 n4574 n4578 n4579 n4581 n4582 n4584 n4585 n4586 n4587 n4589 n4590 n4592 n4593 n4595 n4596 n4597 n4599 n4600 n4602 n4603 n4604 n4605 n4606 n4608 n4609 n4610 n4611 n4613 n4614 n4616 n4617 n4619 n4621 n4622 n4623 n4625 n4626 n4627 n4629 n4630 n4631 n4654 n4655 n4656 n4657 n4658 n4659 n4660 n4661 n4662 n4663 n4665 n4666 n4667 n4668 n4670 n4671 n4672 n4674 n4675 n4676 n4678 n4679 n4680 n4703 n4704 n4705 n4706 n4707 n4708 n4709 n4710 n4711 n4712 n4714 n4715 n4716 n4717 n4719 n4720 n4721 n4723 n4724 n4725 n4727 n4728 n4729 n4755 n4759 n4760 n4762 n4763 n4764 n4765 n4767 n4768 n4770 n4771 n4773 n4774 n4775 n4777 n4778 n4780 n4781 n4782 n4783 n4784 n4786 n4787 n4788 n4789 n4791 n4792 n4793 n4795 n4796 n4797 n4799 n4800 n4801 n4809 n4848 n4852 n4854 n4855 n4858 n4859 n4860 n4862 n4863 n4865 n4866 n4868 n4869 n4870 n4872 n4873 n4875 n4876 n4877 n4878 n4879 n4881 n4882 n4883 n4885 n4887 n4888 n489 n4890 n4891 n4894 n4896 n4897 n4898 n4900 n4901 n4902 n4904 n4905 n4906 n4915 n4916 n4917 n4918 n4920 n4921 n4922 n4924 n4926 n4927 n4928 n4930 n4931 n4932 n4934 n4935 n4936 n4940 n4941 n4944 n4945 n4946 n4947 n4948 n4949 n4950 n4951 n4952 n4953 n4954 n4955 n4956 n4957 n4958 n4959 n4960 n4961 n4962 n4963 n4964 n4965 n4966 n4967 n4968 n4969 n4970 n4971 n4972 n4973 n4974 n4975 n4976 n4977 n4978 n4979 n4980 n4981 n4982 n4983 n4984 n4985 n4986 n4987 n4988 n4989 n4990 n4991 n4992 n4993 n4994 n4995 n4996 n4997 n4998 n4999 n5000 n5001 n5002 n511 n5120 n5121 n5124 n5125 n5128 n5129 n5131 n5132 n5134 n5135 n5137 n5138 n5140 n5141 n5143 n5144 n5145 n5146 n5148 n5149 n5151 n5152 n5154 n5155 n5157 n5158 n5160 n5161 n5163 n5164 n5166 n5167 n5169 n5170 n5171 n5172 n5174 n5175 n5177 n5178 n5180 n5181 n5183 n5184 n5186 n5187 n5189 n5190 n5192 n5193 n5195 n5196 n5197 n5198 n5200 n5201 n5203 n5204 n5206 n5207 n5209 n521 n5210 n5212 n5213 n5215 n5216 n5218 n5219 n5221 n5222 n5223 n5224 n5226 n5227 n5229 n5230 n5232 n5233 n5235 n5236 n5238 n5239 n5241 n5242 n5244 n5245 n5246 n5247 n5248 n5250 n5251 n5253 n5254 n5256 n5257 n5259 n5260 n5262 n5263 n5265 n5266 n5267 n5268 n527 n5270 n5271 n5273 n5274 n5276 n5277 n5279 n5280 n5282 n5283 n5284 n5285 n5287 n5288 n5290 n5291 n5293 n5294 n5296 n5297 n5299 n530 n5300 n5301 n5302 n5304 n5305 n5307 n5308 n5310 n5311 n5313 n5314 n5316 n5317 n5319 n5320 n5322 n5323 n5324 n5325 n5326 n5328 n5329 n5331 n5332 n5334 n5335 n5337 n5338 n5340 n5341 n5343 n5344 n5346 n5347 n5348 n5349 n5350 n5352 n5353 n5355 n5356 n5358 n5359 n5361 n5362 n5364 n5365 n5367 n5368 n5370 n5371 n5372 n5373 n5374 n5376 n5377 n5379 n5380 n5382 n5383 n5385 n5386 n5388 n5389 n5391 n5392 n5394 n5395 n5396 n5397 n5398 n5400 n5401 n5403 n5404 n5406 n5407 n5409 n5410 n5412 n5413 n5415 n5416 n5417 n5418 n5419 n5420 n5422 n5423 n5425 n5426 n5428 n5429 n5431 n5432 n5434 n5435 n5436 n5437 n5438 n5440 n5441 n5443 n5444 n5446 n5447 n5449 n5450 n5451 n5452 n5453 n5455 n5456 n5458 n5459 n5461 n5462 n5464 n5465 n5466 n5467 n5468 n5470 n5471 n5473 n5474 n5476 n5494 n5495 n5497 n5498 n5500 n5518 n5519 n5521 n5522 n5524 n5542 n5543 n5545 n5546 n5548 n5566 n5567 n5569 n5586 n5588 n56 n565 n569 n572 n575 n58 n618 n63 n647 n65 n657 n663 n666 n7 n701 n705 n708 n711 n716 n731 n741 n753 n764 n77 n78 n793 n797 n819 n82 n823 n826 n829 n830 n836 n839 n861 n864 n865 n866 n867 n868 n869 n870 n871 n872 n873 n874 n875 n876 n877 n878 n879 n880 n881 n882 n883 n884 n885 n886 n887 n888 n889 n890 n891 n892 n893 n894 n895 n896 n897 n898 n899 n900 n901 n902 n903 n914 n917 n95)

theorem drv864_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n864 (Function.update z (0 : Fin 8) t))
      (n4578 z) (z 0) :=
  update_mul_at z 0 n105 n10 (n147 z) (n147 z)
    (drv105_0 z hz) (drv10_0 z hz)

theorem drv864_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n864 (Function.update z (1 : Fin 8) t))
      (n4578 z) (z 1) :=
  update_mul_at z 1 n105 n10 (n147 z) (n147 z)
    (drv105_1 z hz) (drv10_1 z hz)

theorem drv864_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n864 (Function.update z (2 : Fin 8) t))
      (n4578 z) (z 2) :=
  update_mul_at z 2 n105 n10 (n147 z) (n147 z)
    (drv105_2 z hz) (drv10_2 z hz)

theorem drv864_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n864 (Function.update z (3 : Fin 8) t))
      (n4578 z) (z 3) :=
  update_mul_at z 3 n105 n10 (n147 z) (n147 z)
    (drv105_3 z hz) (drv10_3 z hz)

theorem drv864_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n864 (Function.update z (4 : Fin 8) t))
      (n4578 z) (z 4) :=
  update_mul_at z 4 n105 n10 (n147 z) (n147 z)
    (drv105_4 z hz) (drv10_4 z hz)

theorem drv864_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n864 (Function.update z (5 : Fin 8) t))
      (n4578 z) (z 5) :=
  update_mul_at z 5 n105 n10 (n147 z) (n147 z)
    (drv105_5 z hz) (drv10_5 z hz)

theorem drv864_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n864 (Function.update z (6 : Fin 8) t))
      (n4578 z) (z 6) :=
  update_mul_at z 6 n105 n10 (n147 z) (n147 z)
    (drv105_6 z hz) (drv10_6 z hz)

theorem drv864_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n864 (Function.update z (7 : Fin 8) t))
      (n4578 z) (z 7) :=
  update_mul_at z 7 n105 n10 (n147 z) (n147 z)
    (drv105_7 z hz) (drv10_7 z hz)

theorem drv865_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n865 (Function.update z (0 : Fin 8) t))
      (n4579 z) (z 0) :=
  (drv247_0 z hz).add (drv864_0 z hz)

theorem drv865_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n865 (Function.update z (1 : Fin 8) t))
      (n4579 z) (z 1) :=
  (drv247_1 z hz).add (drv864_1 z hz)

theorem drv865_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n865 (Function.update z (2 : Fin 8) t))
      (n4579 z) (z 2) :=
  (drv247_2 z hz).add (drv864_2 z hz)

theorem drv865_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n865 (Function.update z (3 : Fin 8) t))
      (n4579 z) (z 3) :=
  (drv247_3 z hz).add (drv864_3 z hz)

theorem drv865_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n865 (Function.update z (4 : Fin 8) t))
      (n4852 z) (z 4) :=
  (drv247_4 z hz).add (drv864_4 z hz)

theorem drv865_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n865 (Function.update z (5 : Fin 8) t))
      (n4579 z) (z 5) :=
  (drv247_5 z hz).add (drv864_5 z hz)

theorem drv865_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n865 (Function.update z (6 : Fin 8) t))
      (n4579 z) (z 6) :=
  (drv247_6 z hz).add (drv864_6 z hz)

theorem drv865_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n865 (Function.update z (7 : Fin 8) t))
      (n4579 z) (z 7) :=
  (drv247_7 z hz).add (drv864_7 z hz)

theorem drv866_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n866 (Function.update z (0 : Fin 8) t))
      (n4581 z) (z 0) :=
  update_mul_at z 0 n865 n58 (n4579 z) (n291 z)
    (drv865_0 z hz) (drv58_0 z hz)

theorem drv866_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n866 (Function.update z (1 : Fin 8) t))
      (n4581 z) (z 1) :=
  update_mul_at z 1 n865 n58 (n4579 z) (n291 z)
    (drv865_1 z hz) (drv58_1 z hz)

theorem drv866_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n866 (Function.update z (2 : Fin 8) t))
      (n4581 z) (z 2) :=
  update_mul_at z 2 n865 n58 (n4579 z) (n291 z)
    (drv865_2 z hz) (drv58_2 z hz)

theorem drv866_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n866 (Function.update z (3 : Fin 8) t))
      (n4759 z) (z 3) :=
  update_mul_at z 3 n865 n58 (n4579 z) (n741 z)
    (drv865_3 z hz) (drv58_3 z hz)

theorem drv866_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n866 (Function.update z (4 : Fin 8) t))
      (n4854 z) (z 4) :=
  update_mul_at z 4 n865 n58 (n4852 z) (n291 z)
    (drv865_4 z hz) (drv58_4 z hz)

theorem drv866_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n866 (Function.update z (5 : Fin 8) t))
      (n4581 z) (z 5) :=
  update_mul_at z 5 n865 n58 (n4579 z) (n291 z)
    (drv865_5 z hz) (drv58_5 z hz)

theorem drv866_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n866 (Function.update z (6 : Fin 8) t))
      (n4581 z) (z 6) :=
  update_mul_at z 6 n865 n58 (n4579 z) (n291 z)
    (drv865_6 z hz) (drv58_6 z hz)

theorem drv866_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n866 (Function.update z (7 : Fin 8) t))
      (n4581 z) (z 7) :=
  update_mul_at z 7 n865 n58 (n4579 z) (n291 z)
    (drv865_7 z hz) (drv58_7 z hz)

theorem drv867_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n867 (Function.update z (0 : Fin 8) t))
      (n4582 z) (z 0) :=
  (drv866_0 z hz).add (drv374_0 z hz)

theorem drv867_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n867 (Function.update z (1 : Fin 8) t))
      (n4582 z) (z 1) :=
  (drv866_1 z hz).add (drv374_1 z hz)

theorem drv867_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n867 (Function.update z (2 : Fin 8) t))
      (n4582 z) (z 2) :=
  (drv866_2 z hz).add (drv374_2 z hz)

theorem drv867_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n867 (Function.update z (3 : Fin 8) t))
      (n4760 z) (z 3) :=
  (drv866_3 z hz).add (drv374_3 z hz)

theorem drv867_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n867 (Function.update z (4 : Fin 8) t))
      (n4855 z) (z 4) :=
  (drv866_4 z hz).add (drv374_4 z hz)

theorem drv867_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n867 (Function.update z (5 : Fin 8) t))
      (n4582 z) (z 5) :=
  (drv866_5 z hz).add (drv374_5 z hz)

theorem drv867_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n867 (Function.update z (6 : Fin 8) t))
      (n4582 z) (z 6) :=
  (drv866_6 z hz).add (drv374_6 z hz)

theorem drv867_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n867 (Function.update z (7 : Fin 8) t))
      (n4582 z) (z 7) :=
  (drv866_7 z hz).add (drv374_7 z hz)

theorem drv868_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n868 (Function.update z (0 : Fin 8) t))
      (n4584 z) (z 0) :=
  update_mul_at z 0 n867 n109 (n4582 z) (n380 z)
    (drv867_0 z hz) (drv109_0 z hz)

theorem drv868_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n868 (Function.update z (1 : Fin 8) t))
      (n4584 z) (z 1) :=
  update_mul_at z 1 n867 n109 (n4582 z) (n380 z)
    (drv867_1 z hz) (drv109_1 z hz)

theorem drv868_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n868 (Function.update z (2 : Fin 8) t))
      (n4584 z) (z 2) :=
  update_mul_at z 2 n867 n109 (n4582 z) (n380 z)
    (drv867_2 z hz) (drv109_2 z hz)

theorem drv868_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n868 (Function.update z (3 : Fin 8) t))
      (n4762 z) (z 3) :=
  update_mul_at z 3 n867 n109 (n4760 z) (n797 z)
    (drv867_3 z hz) (drv109_3 z hz)

theorem drv868_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n868 (Function.update z (4 : Fin 8) t))
      (n4858 z) (z 4) :=
  update_mul_at z 4 n867 n109 (n4855 z) (n871 z)
    (drv867_4 z hz) (drv109_4 z hz)

theorem drv868_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n868 (Function.update z (5 : Fin 8) t))
      (n4584 z) (z 5) :=
  update_mul_at z 5 n867 n109 (n4582 z) (n380 z)
    (drv867_5 z hz) (drv109_5 z hz)

theorem drv868_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n868 (Function.update z (6 : Fin 8) t))
      (n4584 z) (z 6) :=
  update_mul_at z 6 n867 n109 (n4582 z) (n380 z)
    (drv867_6 z hz) (drv109_6 z hz)

theorem drv868_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n868 (Function.update z (7 : Fin 8) t))
      (n4584 z) (z 7) :=
  update_mul_at z 7 n867 n109 (n4582 z) (n380 z)
    (drv867_7 z hz) (drv109_7 z hz)

theorem drv869_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n869 (Function.update z (0 : Fin 8) t))
      (n4585 z) (z 0) :=
  update_mul_at z 0 n10 n56 (n147 z) (n263 z)
    (drv10_0 z hz) (drv56_0 z hz)

theorem drv869_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n869 (Function.update z (1 : Fin 8) t))
      (n4585 z) (z 1) :=
  update_mul_at z 1 n10 n56 (n147 z) (n263 z)
    (drv10_1 z hz) (drv56_1 z hz)

theorem drv869_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n869 (Function.update z (2 : Fin 8) t))
      (n4585 z) (z 2) :=
  update_mul_at z 2 n10 n56 (n147 z) (n263 z)
    (drv10_2 z hz) (drv56_2 z hz)

theorem drv869_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n869 (Function.update z (3 : Fin 8) t))
      (n4763 z) (z 3) :=
  update_mul_at z 3 n10 n56 (n147 z) (n731 z)
    (drv10_3 z hz) (drv56_3 z hz)

theorem drv869_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n869 (Function.update z (4 : Fin 8) t))
      (n4585 z) (z 4) :=
  update_mul_at z 4 n10 n56 (n147 z) (n263 z)
    (drv10_4 z hz) (drv56_4 z hz)

theorem drv869_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n869 (Function.update z (5 : Fin 8) t))
      (n4585 z) (z 5) :=
  update_mul_at z 5 n10 n56 (n147 z) (n263 z)
    (drv10_5 z hz) (drv56_5 z hz)

theorem drv869_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n869 (Function.update z (6 : Fin 8) t))
      (n4585 z) (z 6) :=
  update_mul_at z 6 n10 n56 (n147 z) (n263 z)
    (drv10_6 z hz) (drv56_6 z hz)

theorem drv869_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n869 (Function.update z (7 : Fin 8) t))
      (n4585 z) (z 7) :=
  update_mul_at z 7 n10 n56 (n147 z) (n263 z)
    (drv10_7 z hz) (drv56_7 z hz)

theorem drv870_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n870 (Function.update z (0 : Fin 8) t))
      (n4586 z) (z 0) :=
  (drv869_0 z hz).add (drv378_0 z hz)

theorem drv870_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n870 (Function.update z (1 : Fin 8) t))
      (n4586 z) (z 1) :=
  (drv869_1 z hz).add (drv378_1 z hz)

theorem drv870_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n870 (Function.update z (2 : Fin 8) t))
      (n4586 z) (z 2) :=
  (drv869_2 z hz).add (drv378_2 z hz)

theorem drv870_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n870 (Function.update z (3 : Fin 8) t))
      (n4764 z) (z 3) :=
  (drv869_3 z hz).add (drv378_3 z hz)

theorem drv870_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n870 (Function.update z (4 : Fin 8) t))
      (n4859 z) (z 4) :=
  (drv869_4 z hz).add (drv378_4 z hz)

theorem drv870_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n870 (Function.update z (5 : Fin 8) t))
      (n4586 z) (z 5) :=
  (drv869_5 z hz).add (drv378_5 z hz)

theorem drv870_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n870 (Function.update z (6 : Fin 8) t))
      (n4586 z) (z 6) :=
  (drv869_6 z hz).add (drv378_6 z hz)

theorem drv870_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n870 (Function.update z (7 : Fin 8) t))
      (n4586 z) (z 7) :=
  (drv869_7 z hz).add (drv378_7 z hz)

theorem drv871_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n871 (Function.update z (0 : Fin 8) t))
      (n4587 z) (z 0) :=
  (drv147_0 z hz).add (drv870_0 z hz)

theorem drv871_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n871 (Function.update z (1 : Fin 8) t))
      (n4587 z) (z 1) :=
  (drv147_1 z hz).add (drv870_1 z hz)

theorem drv871_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n871 (Function.update z (2 : Fin 8) t))
      (n4587 z) (z 2) :=
  (drv147_2 z hz).add (drv870_2 z hz)

theorem drv871_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n871 (Function.update z (3 : Fin 8) t))
      (n4765 z) (z 3) :=
  (drv147_3 z hz).add (drv870_3 z hz)

theorem drv871_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n871 (Function.update z (4 : Fin 8) t))
      (n4860 z) (z 4) :=
  (drv147_4 z hz).add (drv870_4 z hz)

theorem drv871_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n871 (Function.update z (5 : Fin 8) t))
      (n4587 z) (z 5) :=
  (drv147_5 z hz).add (drv870_5 z hz)

theorem drv871_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n871 (Function.update z (6 : Fin 8) t))
      (n4587 z) (z 6) :=
  (drv147_6 z hz).add (drv870_6 z hz)

theorem drv871_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n871 (Function.update z (7 : Fin 8) t))
      (n4587 z) (z 7) :=
  (drv147_7 z hz).add (drv870_7 z hz)

theorem drv872_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n872 (Function.update z (0 : Fin 8) t))
      (n4589 z) (z 0) :=
  update_mul_at z 0 n107 n871 (n375 z) (n4587 z)
    (drv107_0 z hz) (drv871_0 z hz)

theorem drv872_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n872 (Function.update z (1 : Fin 8) t))
      (n4589 z) (z 1) :=
  update_mul_at z 1 n107 n871 (n375 z) (n4587 z)
    (drv107_1 z hz) (drv871_1 z hz)

theorem drv872_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n872 (Function.update z (2 : Fin 8) t))
      (n4589 z) (z 2) :=
  update_mul_at z 2 n107 n871 (n375 z) (n4587 z)
    (drv107_2 z hz) (drv871_2 z hz)

theorem drv872_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n872 (Function.update z (3 : Fin 8) t))
      (n4767 z) (z 3) :=
  update_mul_at z 3 n107 n871 (n793 z) (n4765 z)
    (drv107_3 z hz) (drv871_3 z hz)

theorem drv872_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n872 (Function.update z (4 : Fin 8) t))
      (n4862 z) (z 4) :=
  update_mul_at z 4 n107 n871 (n867 z) (n4860 z)
    (drv107_4 z hz) (drv871_4 z hz)

theorem drv872_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n872 (Function.update z (5 : Fin 8) t))
      (n4589 z) (z 5) :=
  update_mul_at z 5 n107 n871 (n375 z) (n4587 z)
    (drv107_5 z hz) (drv871_5 z hz)

theorem drv872_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n872 (Function.update z (6 : Fin 8) t))
      (n4589 z) (z 6) :=
  update_mul_at z 6 n107 n871 (n375 z) (n4587 z)
    (drv107_6 z hz) (drv871_6 z hz)

theorem drv872_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n872 (Function.update z (7 : Fin 8) t))
      (n4589 z) (z 7) :=
  update_mul_at z 7 n107 n871 (n375 z) (n4587 z)
    (drv107_7 z hz) (drv871_7 z hz)

theorem drv873_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n873 (Function.update z (0 : Fin 8) t))
      (n4590 z) (z 0) :=
  (drv868_0 z hz).add (drv872_0 z hz)

theorem drv873_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n873 (Function.update z (1 : Fin 8) t))
      (n4590 z) (z 1) :=
  (drv868_1 z hz).add (drv872_1 z hz)

theorem drv873_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n873 (Function.update z (2 : Fin 8) t))
      (n4590 z) (z 2) :=
  (drv868_2 z hz).add (drv872_2 z hz)

theorem drv873_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n873 (Function.update z (3 : Fin 8) t))
      (n4768 z) (z 3) :=
  (drv868_3 z hz).add (drv872_3 z hz)

theorem drv873_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n873 (Function.update z (4 : Fin 8) t))
      (n4863 z) (z 4) :=
  (drv868_4 z hz).add (drv872_4 z hz)

theorem drv873_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n873 (Function.update z (5 : Fin 8) t))
      (n4590 z) (z 5) :=
  (drv868_5 z hz).add (drv872_5 z hz)

theorem drv873_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n873 (Function.update z (6 : Fin 8) t))
      (n4590 z) (z 6) :=
  (drv868_6 z hz).add (drv872_6 z hz)

theorem drv873_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n873 (Function.update z (7 : Fin 8) t))
      (n4590 z) (z 7) :=
  (drv868_7 z hz).add (drv872_7 z hz)

theorem drv874_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n874 (Function.update z (0 : Fin 8) t))
      (n4592 z) (z 0) :=
  update_mul_at z 0 n12 n873 (n147 z) (n4590 z)
    (drv12_0 z hz) (drv873_0 z hz)

theorem drv874_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n874 (Function.update z (1 : Fin 8) t))
      (n4592 z) (z 1) :=
  update_mul_at z 1 n12 n873 (n147 z) (n4590 z)
    (drv12_1 z hz) (drv873_1 z hz)

theorem drv874_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n874 (Function.update z (2 : Fin 8) t))
      (n4592 z) (z 2) :=
  update_mul_at z 2 n12 n873 (n147 z) (n4590 z)
    (drv12_2 z hz) (drv873_2 z hz)

theorem drv874_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n874 (Function.update z (3 : Fin 8) t))
      (n4770 z) (z 3) :=
  update_mul_at z 3 n12 n873 (n147 z) (n4768 z)
    (drv12_3 z hz) (drv873_3 z hz)

theorem drv874_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n874 (Function.update z (4 : Fin 8) t))
      (n4865 z) (z 4) :=
  update_mul_at z 4 n12 n873 (n147 z) (n4863 z)
    (drv12_4 z hz) (drv873_4 z hz)

theorem drv874_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n874 (Function.update z (5 : Fin 8) t))
      (n4592 z) (z 5) :=
  update_mul_at z 5 n12 n873 (n147 z) (n4590 z)
    (drv12_5 z hz) (drv873_5 z hz)

theorem drv874_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n874 (Function.update z (6 : Fin 8) t))
      (n4592 z) (z 6) :=
  update_mul_at z 6 n12 n873 (n147 z) (n4590 z)
    (drv12_6 z hz) (drv873_6 z hz)

theorem drv874_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n874 (Function.update z (7 : Fin 8) t))
      (n4592 z) (z 7) :=
  update_mul_at z 7 n12 n873 (n147 z) (n4590 z)
    (drv12_7 z hz) (drv873_7 z hz)

theorem drv875_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n875 (Function.update z (0 : Fin 8) t))
      (n4593 z) (z 0) :=
  (drv370_0 z hz).add (drv874_0 z hz)

theorem drv875_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n875 (Function.update z (1 : Fin 8) t))
      (n4593 z) (z 1) :=
  (drv370_1 z hz).add (drv874_1 z hz)

theorem drv875_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n875 (Function.update z (2 : Fin 8) t))
      (n4593 z) (z 2) :=
  (drv370_2 z hz).add (drv874_2 z hz)

theorem drv875_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n875 (Function.update z (3 : Fin 8) t))
      (n4771 z) (z 3) :=
  (drv370_3 z hz).add (drv874_3 z hz)

theorem drv875_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n875 (Function.update z (4 : Fin 8) t))
      (n4866 z) (z 4) :=
  (drv370_4 z hz).add (drv874_4 z hz)

theorem drv875_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n875 (Function.update z (5 : Fin 8) t))
      (n4593 z) (z 5) :=
  (drv370_5 z hz).add (drv874_5 z hz)

theorem drv875_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n875 (Function.update z (6 : Fin 8) t))
      (n4593 z) (z 6) :=
  (drv370_6 z hz).add (drv874_6 z hz)

theorem drv875_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n875 (Function.update z (7 : Fin 8) t))
      (n4593 z) (z 7) :=
  (drv370_7 z hz).add (drv874_7 z hz)

theorem drv876_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n876 (Function.update z (0 : Fin 8) t))
      (n4595 z) (z 0) :=
  update_mul_at z 0 n875 n63 (n4593 z) (n333 z)
    (drv875_0 z hz) (drv63_0 z hz)

theorem drv876_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n876 (Function.update z (1 : Fin 8) t))
      (n4654 z) (z 1) :=
  update_mul_at z 1 n875 n63 (n4593 z) (n530 z)
    (drv875_1 z hz) (drv63_1 z hz)

theorem drv876_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n876 (Function.update z (2 : Fin 8) t))
      (n4703 z) (z 2) :=
  update_mul_at z 2 n875 n63 (n4593 z) (n666 z)
    (drv875_2 z hz) (drv63_2 z hz)

theorem drv876_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n876 (Function.update z (3 : Fin 8) t))
      (n4773 z) (z 3) :=
  update_mul_at z 3 n875 n63 (n4771 z) (n764 z)
    (drv875_3 z hz) (drv63_3 z hz)

theorem drv876_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n876 (Function.update z (4 : Fin 8) t))
      (n4868 z) (z 4) :=
  update_mul_at z 4 n875 n63 (n4866 z) (n764 z)
    (drv875_4 z hz) (drv63_4 z hz)

theorem drv876_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n876 (Function.update z (5 : Fin 8) t))
      (n4915 z) (z 5) :=
  update_mul_at z 5 n875 n63 (n4593 z) (n764 z)
    (drv875_5 z hz) (drv63_5 z hz)

theorem drv876_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n876 (Function.update z (6 : Fin 8) t))
      (n4915 z) (z 6) :=
  update_mul_at z 6 n875 n63 (n4593 z) (n764 z)
    (drv875_6 z hz) (drv63_6 z hz)

theorem drv876_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n876 (Function.update z (7 : Fin 8) t))
      (n4915 z) (z 7) :=
  update_mul_at z 7 n875 n63 (n4593 z) (n764 z)
    (drv875_7 z hz) (drv63_7 z hz)

theorem drv877_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n877 (Function.update z (0 : Fin 8) t))
      (n4596 z) (z 0) :=
  (drv876_0 z hz).add (drv803_0 z hz)

theorem drv877_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n877 (Function.update z (1 : Fin 8) t))
      (n4655 z) (z 1) :=
  (drv876_1 z hz).add (drv803_1 z hz)

theorem drv877_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n877 (Function.update z (2 : Fin 8) t))
      (n4704 z) (z 2) :=
  (drv876_2 z hz).add (drv803_2 z hz)

theorem drv877_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n877 (Function.update z (3 : Fin 8) t))
      (n4774 z) (z 3) :=
  (drv876_3 z hz).add (drv803_3 z hz)

theorem drv877_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n877 (Function.update z (4 : Fin 8) t))
      (n4869 z) (z 4) :=
  (drv876_4 z hz).add (drv803_4 z hz)

theorem drv877_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n877 (Function.update z (5 : Fin 8) t))
      (n4916 z) (z 5) :=
  (drv876_5 z hz).add (drv803_5 z hz)

theorem drv877_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n877 (Function.update z (6 : Fin 8) t))
      (n4916 z) (z 6) :=
  (drv876_6 z hz).add (drv803_6 z hz)

theorem drv877_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n877 (Function.update z (7 : Fin 8) t))
      (n4916 z) (z 7) :=
  (drv876_7 z hz).add (drv803_7 z hz)

theorem drv878_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n878 (Function.update z (0 : Fin 8) t))
      (n4597 z) (z 0) :=
  (drv863_0 z hz).add (drv877_0 z hz)

theorem drv878_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n878 (Function.update z (1 : Fin 8) t))
      (n4656 z) (z 1) :=
  (drv863_1 z hz).add (drv877_1 z hz)

theorem drv878_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n878 (Function.update z (2 : Fin 8) t))
      (n4705 z) (z 2) :=
  (drv863_2 z hz).add (drv877_2 z hz)

theorem drv878_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n878 (Function.update z (3 : Fin 8) t))
      (n4775 z) (z 3) :=
  (drv863_3 z hz).add (drv877_3 z hz)

theorem drv878_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n878 (Function.update z (4 : Fin 8) t))
      (n4870 z) (z 4) :=
  (drv863_4 z hz).add (drv877_4 z hz)

theorem drv878_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n878 (Function.update z (5 : Fin 8) t))
      (n4917 z) (z 5) :=
  (drv863_5 z hz).add (drv877_5 z hz)

theorem drv878_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n878 (Function.update z (6 : Fin 8) t))
      (n4917 z) (z 6) :=
  (drv863_6 z hz).add (drv877_6 z hz)

theorem drv878_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n878 (Function.update z (7 : Fin 8) t))
      (n4917 z) (z 7) :=
  (drv863_7 z hz).add (drv877_7 z hz)

theorem drv879_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n879 (Function.update z (0 : Fin 8) t))
      (n4599 z) (z 0) :=
  update_mul_at z 0 n65 n861 (n323 z) (n4574 z)
    (drv65_0 z hz) (drv861_0 z hz)

theorem drv879_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n879 (Function.update z (1 : Fin 8) t))
      (n4657 z) (z 1) :=
  update_mul_at z 1 n65 n861 (n521 z) (n4574 z)
    (drv65_1 z hz) (drv861_1 z hz)

theorem drv879_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n879 (Function.update z (2 : Fin 8) t))
      (n4706 z) (z 2) :=
  update_mul_at z 2 n65 n861 (n657 z) (n4574 z)
    (drv65_2 z hz) (drv861_2 z hz)

theorem drv879_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n879 (Function.update z (3 : Fin 8) t))
      (n4777 z) (z 3) :=
  update_mul_at z 3 n65 n861 (n657 z) (n4755 z)
    (drv65_3 z hz) (drv861_3 z hz)

theorem drv879_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n879 (Function.update z (4 : Fin 8) t))
      (n4872 z) (z 4) :=
  update_mul_at z 4 n65 n861 (n657 z) (n4848 z)
    (drv65_4 z hz) (drv861_4 z hz)

theorem drv879_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n879 (Function.update z (5 : Fin 8) t))
      (n4706 z) (z 5) :=
  update_mul_at z 5 n65 n861 (n657 z) (n4574 z)
    (drv65_5 z hz) (drv861_5 z hz)

theorem drv879_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n879 (Function.update z (6 : Fin 8) t))
      (n4706 z) (z 6) :=
  update_mul_at z 6 n65 n861 (n657 z) (n4574 z)
    (drv65_6 z hz) (drv861_6 z hz)

theorem drv879_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n879 (Function.update z (7 : Fin 8) t))
      (n4706 z) (z 7) :=
  update_mul_at z 7 n65 n861 (n657 z) (n4574 z)
    (drv65_7 z hz) (drv861_7 z hz)

theorem drv880_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n880 (Function.update z (0 : Fin 8) t))
      (n4600 z) (z 0) :=
  (drv688_0 z hz).add (drv879_0 z hz)

theorem drv880_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n880 (Function.update z (1 : Fin 8) t))
      (n4658 z) (z 1) :=
  (drv688_1 z hz).add (drv879_1 z hz)

theorem drv880_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n880 (Function.update z (2 : Fin 8) t))
      (n4707 z) (z 2) :=
  (drv688_2 z hz).add (drv879_2 z hz)

theorem drv880_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n880 (Function.update z (3 : Fin 8) t))
      (n4778 z) (z 3) :=
  (drv688_3 z hz).add (drv879_3 z hz)

theorem drv880_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n880 (Function.update z (4 : Fin 8) t))
      (n4873 z) (z 4) :=
  (drv688_4 z hz).add (drv879_4 z hz)

theorem drv880_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n880 (Function.update z (5 : Fin 8) t))
      (n4707 z) (z 5) :=
  (drv688_5 z hz).add (drv879_5 z hz)

theorem drv880_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n880 (Function.update z (6 : Fin 8) t))
      (n4707 z) (z 6) :=
  (drv688_6 z hz).add (drv879_6 z hz)

theorem drv880_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n880 (Function.update z (7 : Fin 8) t))
      (n4707 z) (z 7) :=
  (drv688_7 z hz).add (drv879_7 z hz)

theorem drv881_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n881 (Function.update z (0 : Fin 8) t))
      (n4602 z) (z 0) :=
  update_mul_at z 0 n116 n873 (n330 z) (n4590 z)
    (drv116_0 z hz) (drv873_0 z hz)

theorem drv881_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n881 (Function.update z (1 : Fin 8) t))
      (n4659 z) (z 1) :=
  update_mul_at z 1 n116 n873 (n527 z) (n4590 z)
    (drv116_1 z hz) (drv873_1 z hz)

theorem drv881_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n881 (Function.update z (2 : Fin 8) t))
      (n4708 z) (z 2) :=
  update_mul_at z 2 n116 n873 (n663 z) (n4590 z)
    (drv116_2 z hz) (drv873_2 z hz)

theorem drv881_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n881 (Function.update z (3 : Fin 8) t))
      (n4780 z) (z 3) :=
  update_mul_at z 3 n116 n873 (n663 z) (n4768 z)
    (drv116_3 z hz) (drv873_3 z hz)

theorem drv881_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n881 (Function.update z (4 : Fin 8) t))
      (n4875 z) (z 4) :=
  update_mul_at z 4 n116 n873 (n663 z) (n4863 z)
    (drv116_4 z hz) (drv873_4 z hz)

theorem drv881_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n881 (Function.update z (5 : Fin 8) t))
      (n4708 z) (z 5) :=
  update_mul_at z 5 n116 n873 (n663 z) (n4590 z)
    (drv116_5 z hz) (drv873_5 z hz)

theorem drv881_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n881 (Function.update z (6 : Fin 8) t))
      (n4708 z) (z 6) :=
  update_mul_at z 6 n116 n873 (n663 z) (n4590 z)
    (drv116_6 z hz) (drv873_6 z hz)

theorem drv881_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n881 (Function.update z (7 : Fin 8) t))
      (n4708 z) (z 7) :=
  update_mul_at z 7 n116 n873 (n663 z) (n4590 z)
    (drv116_7 z hz) (drv873_7 z hz)

theorem drv882_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n882 (Function.update z (0 : Fin 8) t))
      (n4603 z) (z 0) :=
  (drv690_0 z hz).add (drv881_0 z hz)

theorem drv882_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n882 (Function.update z (1 : Fin 8) t))
      (n4660 z) (z 1) :=
  (drv690_1 z hz).add (drv881_1 z hz)

theorem drv882_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n882 (Function.update z (2 : Fin 8) t))
      (n4709 z) (z 2) :=
  (drv690_2 z hz).add (drv881_2 z hz)

theorem drv882_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n882 (Function.update z (3 : Fin 8) t))
      (n4781 z) (z 3) :=
  (drv690_3 z hz).add (drv881_3 z hz)

theorem drv882_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n882 (Function.update z (4 : Fin 8) t))
      (n4876 z) (z 4) :=
  (drv690_4 z hz).add (drv881_4 z hz)

theorem drv882_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n882 (Function.update z (5 : Fin 8) t))
      (n4709 z) (z 5) :=
  (drv690_5 z hz).add (drv881_5 z hz)

theorem drv882_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n882 (Function.update z (6 : Fin 8) t))
      (n4709 z) (z 6) :=
  (drv690_6 z hz).add (drv881_6 z hz)

theorem drv882_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n882 (Function.update z (7 : Fin 8) t))
      (n4709 z) (z 7) :=
  (drv690_7 z hz).add (drv881_7 z hz)

theorem drv883_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n883 (Function.update z (0 : Fin 8) t))
      (n4604 z) (z 0) :=
  (drv880_0 z hz).add (drv882_0 z hz)

theorem drv883_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n883 (Function.update z (1 : Fin 8) t))
      (n4661 z) (z 1) :=
  (drv880_1 z hz).add (drv882_1 z hz)

theorem drv883_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n883 (Function.update z (2 : Fin 8) t))
      (n4710 z) (z 2) :=
  (drv880_2 z hz).add (drv882_2 z hz)

theorem drv883_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n883 (Function.update z (3 : Fin 8) t))
      (n4782 z) (z 3) :=
  (drv880_3 z hz).add (drv882_3 z hz)

theorem drv883_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n883 (Function.update z (4 : Fin 8) t))
      (n4877 z) (z 4) :=
  (drv880_4 z hz).add (drv882_4 z hz)

theorem drv883_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n883 (Function.update z (5 : Fin 8) t))
      (n4710 z) (z 5) :=
  (drv880_5 z hz).add (drv882_5 z hz)

theorem drv883_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n883 (Function.update z (6 : Fin 8) t))
      (n4710 z) (z 6) :=
  (drv880_6 z hz).add (drv882_6 z hz)

theorem drv883_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n883 (Function.update z (7 : Fin 8) t))
      (n4710 z) (z 7) :=
  (drv880_7 z hz).add (drv882_7 z hz)

theorem drv884_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n884 (Function.update z (0 : Fin 8) t))
      (n4605 z) (z 0) :=
  (drv883_0 z hz).neg

theorem drv884_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n884 (Function.update z (1 : Fin 8) t))
      (n4662 z) (z 1) :=
  (drv883_1 z hz).neg

theorem drv884_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n884 (Function.update z (2 : Fin 8) t))
      (n4711 z) (z 2) :=
  (drv883_2 z hz).neg

theorem drv884_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n884 (Function.update z (3 : Fin 8) t))
      (n4783 z) (z 3) :=
  (drv883_3 z hz).neg

theorem drv884_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n884 (Function.update z (4 : Fin 8) t))
      (n4878 z) (z 4) :=
  (drv883_4 z hz).neg

theorem drv884_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n884 (Function.update z (5 : Fin 8) t))
      (n4711 z) (z 5) :=
  (drv883_5 z hz).neg

theorem drv884_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n884 (Function.update z (6 : Fin 8) t))
      (n4711 z) (z 6) :=
  (drv883_6 z hz).neg

theorem drv884_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n884 (Function.update z (7 : Fin 8) t))
      (n4711 z) (z 7) :=
  (drv883_7 z hz).neg

theorem drv885_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n885 (Function.update z (0 : Fin 8) t))
      (n4606 z) (z 0) :=
  (drv878_0 z hz).add (drv884_0 z hz)

theorem drv885_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n885 (Function.update z (1 : Fin 8) t))
      (n4663 z) (z 1) :=
  (drv878_1 z hz).add (drv884_1 z hz)

theorem drv885_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n885 (Function.update z (2 : Fin 8) t))
      (n4712 z) (z 2) :=
  (drv878_2 z hz).add (drv884_2 z hz)

theorem drv885_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n885 (Function.update z (3 : Fin 8) t))
      (n4784 z) (z 3) :=
  (drv878_3 z hz).add (drv884_3 z hz)

theorem drv885_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n885 (Function.update z (4 : Fin 8) t))
      (n4879 z) (z 4) :=
  (drv878_4 z hz).add (drv884_4 z hz)

theorem drv885_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n885 (Function.update z (5 : Fin 8) t))
      (n4918 z) (z 5) :=
  (drv878_5 z hz).add (drv884_5 z hz)

theorem drv885_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n885 (Function.update z (6 : Fin 8) t))
      (n4918 z) (z 6) :=
  (drv878_6 z hz).add (drv884_6 z hz)

theorem drv885_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n885 (Function.update z (7 : Fin 8) t))
      (n4918 z) (z 7) :=
  (drv878_7 z hz).add (drv884_7 z hz)

theorem drv886_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n886 (Function.update z (0 : Fin 8) t))
      (n4608 z) (z 0) :=
  update_mul_at z 0 n78 n885 (n248 z) (n4606 z)
    (drv78_0 z hz) (drv885_0 z hz)

theorem drv886_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n886 (Function.update z (1 : Fin 8) t))
      (n4665 z) (z 1) :=
  update_mul_at z 1 n78 n885 (n248 z) (n4663 z)
    (drv78_1 z hz) (drv885_1 z hz)

theorem drv886_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n886 (Function.update z (2 : Fin 8) t))
      (n4714 z) (z 2) :=
  update_mul_at z 2 n78 n885 (n248 z) (n4712 z)
    (drv78_2 z hz) (drv885_2 z hz)

theorem drv886_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n886 (Function.update z (3 : Fin 8) t))
      (n4786 z) (z 3) :=
  update_mul_at z 3 n78 n885 (n248 z) (n4784 z)
    (drv78_3 z hz) (drv885_3 z hz)

theorem drv886_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n886 (Function.update z (4 : Fin 8) t))
      (n4881 z) (z 4) :=
  update_mul_at z 4 n78 n885 (n830 z) (n4879 z)
    (drv78_4 z hz) (drv885_4 z hz)

theorem drv886_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n886 (Function.update z (5 : Fin 8) t))
      (n4920 z) (z 5) :=
  update_mul_at z 5 n78 n885 (n248 z) (n4918 z)
    (drv78_5 z hz) (drv885_5 z hz)

theorem drv886_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n886 (Function.update z (6 : Fin 8) t))
      (n4920 z) (z 6) :=
  update_mul_at z 6 n78 n885 (n248 z) (n4918 z)
    (drv78_6 z hz) (drv885_6 z hz)

theorem drv886_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n886 (Function.update z (7 : Fin 8) t))
      (n4920 z) (z 7) :=
  update_mul_at z 7 n78 n885 (n248 z) (n4918 z)
    (drv78_7 z hz) (drv885_7 z hz)

theorem drv887_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n887 (Function.update z (0 : Fin 8) t))
      (n4609 z) (z 0) :=
  (drv858_0 z hz).add (drv886_0 z hz)

theorem drv887_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n887 (Function.update z (1 : Fin 8) t))
      (n4666 z) (z 1) :=
  (drv858_1 z hz).add (drv886_1 z hz)

theorem drv887_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n887 (Function.update z (2 : Fin 8) t))
      (n4715 z) (z 2) :=
  (drv858_2 z hz).add (drv886_2 z hz)

theorem drv887_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n887 (Function.update z (3 : Fin 8) t))
      (n4787 z) (z 3) :=
  (drv858_3 z hz).add (drv886_3 z hz)

theorem drv887_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n887 (Function.update z (4 : Fin 8) t))
      (n4882 z) (z 4) :=
  (drv858_4 z hz).add (drv886_4 z hz)

theorem drv887_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n887 (Function.update z (5 : Fin 8) t))
      (n4921 z) (z 5) :=
  (drv858_5 z hz).add (drv886_5 z hz)

theorem drv887_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n887 (Function.update z (6 : Fin 8) t))
      (n4921 z) (z 6) :=
  (drv858_6 z hz).add (drv886_6 z hz)

theorem drv887_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n887 (Function.update z (7 : Fin 8) t))
      (n4921 z) (z 7) :=
  (drv858_7 z hz).add (drv886_7 z hz)

theorem drv888_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n888 (Function.update z (0 : Fin 8) t))
      (n4610 z) (z 0) :=
  (drv857_0 z hz).add (drv887_0 z hz)

theorem drv888_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n888 (Function.update z (1 : Fin 8) t))
      (n4667 z) (z 1) :=
  (drv857_1 z hz).add (drv887_1 z hz)

theorem drv888_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n888 (Function.update z (2 : Fin 8) t))
      (n4716 z) (z 2) :=
  (drv857_2 z hz).add (drv887_2 z hz)

theorem drv888_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n888 (Function.update z (3 : Fin 8) t))
      (n4788 z) (z 3) :=
  (drv857_3 z hz).add (drv887_3 z hz)

theorem drv888_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n888 (Function.update z (4 : Fin 8) t))
      (n4883 z) (z 4) :=
  (drv857_4 z hz).add (drv887_4 z hz)

theorem drv888_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n888 (Function.update z (5 : Fin 8) t))
      (n4922 z) (z 5) :=
  (drv857_5 z hz).add (drv887_5 z hz)

theorem drv888_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n888 (Function.update z (6 : Fin 8) t))
      (n4922 z) (z 6) :=
  (drv857_6 z hz).add (drv887_6 z hz)

theorem drv888_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n888 (Function.update z (7 : Fin 8) t))
      (n4922 z) (z 7) :=
  (drv857_7 z hz).add (drv887_7 z hz)

theorem drv889_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n889 (Function.update z (0 : Fin 8) t))
      (n4611 z) (z 0) :=
  update_mul_at z 0 n10 n82 (n147 z) (n271 z)
    (drv10_0 z hz) (drv82_0 z hz)

theorem drv889_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n889 (Function.update z (1 : Fin 8) t))
      (n4611 z) (z 1) :=
  update_mul_at z 1 n10 n82 (n147 z) (n271 z)
    (drv10_1 z hz) (drv82_1 z hz)

theorem drv889_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n889 (Function.update z (2 : Fin 8) t))
      (n4611 z) (z 2) :=
  update_mul_at z 2 n10 n82 (n147 z) (n271 z)
    (drv10_2 z hz) (drv82_2 z hz)

theorem drv889_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n889 (Function.update z (3 : Fin 8) t))
      (n4611 z) (z 3) :=
  update_mul_at z 3 n10 n82 (n147 z) (n271 z)
    (drv10_3 z hz) (drv82_3 z hz)

theorem drv889_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n889 (Function.update z (4 : Fin 8) t))
      (n4885 z) (z 4) :=
  update_mul_at z 4 n10 n82 (n147 z) (n836 z)
    (drv10_4 z hz) (drv82_4 z hz)

theorem drv889_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n889 (Function.update z (5 : Fin 8) t))
      (n4611 z) (z 5) :=
  update_mul_at z 5 n10 n82 (n147 z) (n271 z)
    (drv10_5 z hz) (drv82_5 z hz)

theorem drv889_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n889 (Function.update z (6 : Fin 8) t))
      (n4611 z) (z 6) :=
  update_mul_at z 6 n10 n82 (n147 z) (n271 z)
    (drv10_6 z hz) (drv82_6 z hz)

theorem drv889_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n889 (Function.update z (7 : Fin 8) t))
      (n4611 z) (z 7) :=
  update_mul_at z 7 n10 n82 (n147 z) (n271 z)
    (drv10_7 z hz) (drv82_7 z hz)

theorem drv890_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n890 (Function.update z (0 : Fin 8) t))
      (n4613 z) (z 0) :=
  update_mul_at z 0 n4 n836 (n147 z) (n4537 z)
    (drv4_0 z hz) (drv836_0 z hz)

theorem drv890_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n890 (Function.update z (1 : Fin 8) t))
      (n4613 z) (z 1) :=
  update_mul_at z 1 n4 n836 (n147 z) (n4537 z)
    (drv4_1 z hz) (drv836_1 z hz)

theorem drv890_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n890 (Function.update z (2 : Fin 8) t))
      (n4613 z) (z 2) :=
  update_mul_at z 2 n4 n836 (n147 z) (n4537 z)
    (drv4_2 z hz) (drv836_2 z hz)

theorem drv890_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n890 (Function.update z (3 : Fin 8) t))
      (n4613 z) (z 3) :=
  update_mul_at z 3 n4 n836 (n147 z) (n4537 z)
    (drv4_3 z hz) (drv836_3 z hz)

theorem drv890_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n890 (Function.update z (4 : Fin 8) t))
      (n4887 z) (z 4) :=
  update_mul_at z 4 n4 n836 (n10 z) (n4809 z)
    (drv4_4 z hz) (drv836_4 z hz)

theorem drv890_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n890 (Function.update z (5 : Fin 8) t))
      (n4613 z) (z 5) :=
  update_mul_at z 5 n4 n836 (n147 z) (n4537 z)
    (drv4_5 z hz) (drv836_5 z hz)

theorem drv890_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n890 (Function.update z (6 : Fin 8) t))
      (n4613 z) (z 6) :=
  update_mul_at z 6 n4 n836 (n147 z) (n4537 z)
    (drv4_6 z hz) (drv836_6 z hz)

theorem drv890_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n890 (Function.update z (7 : Fin 8) t))
      (n4613 z) (z 7) :=
  update_mul_at z 7 n4 n836 (n147 z) (n4537 z)
    (drv4_7 z hz) (drv836_7 z hz)

theorem drv891_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n891 (Function.update z (0 : Fin 8) t))
      (n4614 z) (z 0) :=
  (drv889_0 z hz).add (drv890_0 z hz)

theorem drv891_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n891 (Function.update z (1 : Fin 8) t))
      (n4614 z) (z 1) :=
  (drv889_1 z hz).add (drv890_1 z hz)

theorem drv891_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n891 (Function.update z (2 : Fin 8) t))
      (n4614 z) (z 2) :=
  (drv889_2 z hz).add (drv890_2 z hz)

theorem drv891_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n891 (Function.update z (3 : Fin 8) t))
      (n4614 z) (z 3) :=
  (drv889_3 z hz).add (drv890_3 z hz)

theorem drv891_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n891 (Function.update z (4 : Fin 8) t))
      (n4888 z) (z 4) :=
  (drv889_4 z hz).add (drv890_4 z hz)

theorem drv891_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n891 (Function.update z (5 : Fin 8) t))
      (n4614 z) (z 5) :=
  (drv889_5 z hz).add (drv890_5 z hz)

theorem drv891_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n891 (Function.update z (6 : Fin 8) t))
      (n4614 z) (z 6) :=
  (drv889_6 z hz).add (drv890_6 z hz)

theorem drv891_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n891 (Function.update z (7 : Fin 8) t))
      (n4614 z) (z 7) :=
  (drv889_7 z hz).add (drv890_7 z hz)

theorem drv892_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n892 (Function.update z (0 : Fin 8) t))
      (n4616 z) (z 0) :=
  update_mul_at z 0 n16 n891 (n147 z) (n4614 z)
    (drv16_0 z hz) (drv891_0 z hz)

theorem drv892_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n892 (Function.update z (1 : Fin 8) t))
      (n4616 z) (z 1) :=
  update_mul_at z 1 n16 n891 (n147 z) (n4614 z)
    (drv16_1 z hz) (drv891_1 z hz)

theorem drv892_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n892 (Function.update z (2 : Fin 8) t))
      (n4616 z) (z 2) :=
  update_mul_at z 2 n16 n891 (n147 z) (n4614 z)
    (drv16_2 z hz) (drv891_2 z hz)

theorem drv892_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n892 (Function.update z (3 : Fin 8) t))
      (n4616 z) (z 3) :=
  update_mul_at z 3 n16 n891 (n147 z) (n4614 z)
    (drv16_3 z hz) (drv891_3 z hz)

theorem drv892_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n892 (Function.update z (4 : Fin 8) t))
      (n4890 z) (z 4) :=
  update_mul_at z 4 n16 n891 (n147 z) (n4888 z)
    (drv16_4 z hz) (drv891_4 z hz)

theorem drv892_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n892 (Function.update z (5 : Fin 8) t))
      (n4616 z) (z 5) :=
  update_mul_at z 5 n16 n891 (n147 z) (n4614 z)
    (drv16_5 z hz) (drv891_5 z hz)

theorem drv892_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n892 (Function.update z (6 : Fin 8) t))
      (n4616 z) (z 6) :=
  update_mul_at z 6 n16 n891 (n147 z) (n4614 z)
    (drv16_6 z hz) (drv891_6 z hz)

theorem drv892_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n892 (Function.update z (7 : Fin 8) t))
      (n4616 z) (z 7) :=
  update_mul_at z 7 n16 n891 (n147 z) (n4614 z)
    (drv16_7 z hz) (drv891_7 z hz)

theorem drv893_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n893 (Function.update z (0 : Fin 8) t))
      (n4617 z) (z 0) :=
  (drv401_0 z hz).add (drv892_0 z hz)

theorem drv893_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n893 (Function.update z (1 : Fin 8) t))
      (n4617 z) (z 1) :=
  (drv401_1 z hz).add (drv892_1 z hz)

theorem drv893_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n893 (Function.update z (2 : Fin 8) t))
      (n4617 z) (z 2) :=
  (drv401_2 z hz).add (drv892_2 z hz)

theorem drv893_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n893 (Function.update z (3 : Fin 8) t))
      (n4617 z) (z 3) :=
  (drv401_3 z hz).add (drv892_3 z hz)

theorem drv893_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n893 (Function.update z (4 : Fin 8) t))
      (n4891 z) (z 4) :=
  (drv401_4 z hz).add (drv892_4 z hz)

theorem drv893_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n893 (Function.update z (5 : Fin 8) t))
      (n4617 z) (z 5) :=
  (drv401_5 z hz).add (drv892_5 z hz)

theorem drv893_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n893 (Function.update z (6 : Fin 8) t))
      (n4617 z) (z 6) :=
  (drv401_6 z hz).add (drv892_6 z hz)

theorem drv893_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n893 (Function.update z (7 : Fin 8) t))
      (n4617 z) (z 7) :=
  (drv401_7 z hz).add (drv892_7 z hz)

theorem drv894_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n894 (Function.update z (0 : Fin 8) t))
      (n4619 z) (z 0) :=
  update_mul_at z 0 n893 n144 (n4617 z) (n415 z)
    (drv893_0 z hz) (drv144_0 z hz)

theorem drv894_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n894 (Function.update z (1 : Fin 8) t))
      (n4668 z) (z 1) :=
  update_mul_at z 1 n893 n144 (n4617 z) (n569 z)
    (drv893_1 z hz) (drv144_1 z hz)

theorem drv894_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n894 (Function.update z (2 : Fin 8) t))
      (n4717 z) (z 2) :=
  update_mul_at z 2 n893 n144 (n4617 z) (n705 z)
    (drv893_2 z hz) (drv144_2 z hz)

theorem drv894_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n894 (Function.update z (3 : Fin 8) t))
      (n4789 z) (z 3) :=
  update_mul_at z 3 n893 n144 (n4617 z) (n823 z)
    (drv893_3 z hz) (drv144_3 z hz)

theorem drv894_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n894 (Function.update z (4 : Fin 8) t))
      (n4894 z) (z 4) :=
  update_mul_at z 4 n893 n144 (n4891 z) (n897 z)
    (drv893_4 z hz) (drv144_4 z hz)

theorem drv894_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n894 (Function.update z (5 : Fin 8) t))
      (n4924 z) (z 5) :=
  update_mul_at z 5 n893 n144 (n4617 z) (n914 z)
    (drv893_5 z hz) (drv144_5 z hz)

theorem drv894_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n894 (Function.update z (6 : Fin 8) t))
      (n4924 z) (z 6) :=
  update_mul_at z 6 n893 n144 (n4617 z) (n914 z)
    (drv893_6 z hz) (drv144_6 z hz)

theorem drv894_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n894 (Function.update z (7 : Fin 8) t))
      (n4924 z) (z 7) :=
  update_mul_at z 7 n893 n144 (n4617 z) (n914 z)
    (drv893_7 z hz) (drv144_7 z hz)

theorem drv895_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n895 (Function.update z (0 : Fin 8) t))
      (n4621 z) (z 0) :=
  update_mul_at z 0 n142 n878 (n411 z) (n4597 z)
    (drv142_0 z hz) (drv878_0 z hz)

theorem drv895_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n895 (Function.update z (1 : Fin 8) t))
      (n4670 z) (z 1) :=
  update_mul_at z 1 n142 n878 (n565 z) (n4656 z)
    (drv142_1 z hz) (drv878_1 z hz)

theorem drv895_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n895 (Function.update z (2 : Fin 8) t))
      (n4719 z) (z 2) :=
  update_mul_at z 2 n142 n878 (n701 z) (n4705 z)
    (drv142_2 z hz) (drv878_2 z hz)

theorem drv895_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n895 (Function.update z (3 : Fin 8) t))
      (n4791 z) (z 3) :=
  update_mul_at z 3 n142 n878 (n819 z) (n4775 z)
    (drv142_3 z hz) (drv878_3 z hz)

theorem drv895_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n895 (Function.update z (4 : Fin 8) t))
      (n4896 z) (z 4) :=
  update_mul_at z 4 n142 n878 (n819 z) (n4870 z)
    (drv142_4 z hz) (drv878_4 z hz)

theorem drv895_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n895 (Function.update z (5 : Fin 8) t))
      (n4926 z) (z 5) :=
  update_mul_at z 5 n142 n878 (n819 z) (n4917 z)
    (drv142_5 z hz) (drv878_5 z hz)

theorem drv895_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n895 (Function.update z (6 : Fin 8) t))
      (n4926 z) (z 6) :=
  update_mul_at z 6 n142 n878 (n819 z) (n4917 z)
    (drv142_6 z hz) (drv878_6 z hz)

theorem drv895_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n895 (Function.update z (7 : Fin 8) t))
      (n4926 z) (z 7) :=
  update_mul_at z 7 n142 n878 (n819 z) (n4917 z)
    (drv142_7 z hz) (drv878_7 z hz)

theorem drv896_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n896 (Function.update z (0 : Fin 8) t))
      (n4622 z) (z 0) :=
  (drv820_0 z hz).add (drv895_0 z hz)

theorem drv896_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n896 (Function.update z (1 : Fin 8) t))
      (n4671 z) (z 1) :=
  (drv820_1 z hz).add (drv895_1 z hz)

theorem drv896_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n896 (Function.update z (2 : Fin 8) t))
      (n4720 z) (z 2) :=
  (drv820_2 z hz).add (drv895_2 z hz)

theorem drv896_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n896 (Function.update z (3 : Fin 8) t))
      (n4792 z) (z 3) :=
  (drv820_3 z hz).add (drv895_3 z hz)

theorem drv896_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n896 (Function.update z (4 : Fin 8) t))
      (n4897 z) (z 4) :=
  (drv820_4 z hz).add (drv895_4 z hz)

theorem drv896_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n896 (Function.update z (5 : Fin 8) t))
      (n4927 z) (z 5) :=
  (drv820_5 z hz).add (drv895_5 z hz)

theorem drv896_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n896 (Function.update z (6 : Fin 8) t))
      (n4927 z) (z 6) :=
  (drv820_6 z hz).add (drv895_6 z hz)

theorem drv896_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n896 (Function.update z (7 : Fin 8) t))
      (n4927 z) (z 7) :=
  (drv820_7 z hz).add (drv895_7 z hz)

theorem drv897_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n897 (Function.update z (0 : Fin 8) t))
      (n4623 z) (z 0) :=
  (drv883_0 z hz).add (drv896_0 z hz)

theorem drv897_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n897 (Function.update z (1 : Fin 8) t))
      (n4672 z) (z 1) :=
  (drv883_1 z hz).add (drv896_1 z hz)

theorem drv897_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n897 (Function.update z (2 : Fin 8) t))
      (n4721 z) (z 2) :=
  (drv883_2 z hz).add (drv896_2 z hz)

theorem drv897_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n897 (Function.update z (3 : Fin 8) t))
      (n4793 z) (z 3) :=
  (drv883_3 z hz).add (drv896_3 z hz)

theorem drv897_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n897 (Function.update z (4 : Fin 8) t))
      (n4898 z) (z 4) :=
  (drv883_4 z hz).add (drv896_4 z hz)

theorem drv897_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n897 (Function.update z (5 : Fin 8) t))
      (n4928 z) (z 5) :=
  (drv883_5 z hz).add (drv896_5 z hz)

theorem drv897_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n897 (Function.update z (6 : Fin 8) t))
      (n4928 z) (z 6) :=
  (drv883_6 z hz).add (drv896_6 z hz)

theorem drv897_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n897 (Function.update z (7 : Fin 8) t))
      (n4928 z) (z 7) :=
  (drv883_7 z hz).add (drv896_7 z hz)

theorem drv898_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n898 (Function.update z (0 : Fin 8) t))
      (n4625 z) (z 0) :=
  update_mul_at z 0 n139 n897 (n406 z) (n4623 z)
    (drv139_0 z hz) (drv897_0 z hz)

theorem drv898_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n898 (Function.update z (1 : Fin 8) t))
      (n4674 z) (z 1) :=
  update_mul_at z 1 n139 n897 (n406 z) (n4672 z)
    (drv139_1 z hz) (drv897_1 z hz)

theorem drv898_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n898 (Function.update z (2 : Fin 8) t))
      (n4723 z) (z 2) :=
  update_mul_at z 2 n139 n897 (n406 z) (n4721 z)
    (drv139_2 z hz) (drv897_2 z hz)

theorem drv898_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n898 (Function.update z (3 : Fin 8) t))
      (n4795 z) (z 3) :=
  update_mul_at z 3 n139 n897 (n406 z) (n4793 z)
    (drv139_3 z hz) (drv897_3 z hz)

theorem drv898_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n898 (Function.update z (4 : Fin 8) t))
      (n4900 z) (z 4) :=
  update_mul_at z 4 n139 n897 (n893 z) (n4898 z)
    (drv139_4 z hz) (drv897_4 z hz)

theorem drv898_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n898 (Function.update z (5 : Fin 8) t))
      (n4930 z) (z 5) :=
  update_mul_at z 5 n139 n897 (n406 z) (n4928 z)
    (drv139_5 z hz) (drv897_5 z hz)

theorem drv898_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n898 (Function.update z (6 : Fin 8) t))
      (n4930 z) (z 6) :=
  update_mul_at z 6 n139 n897 (n406 z) (n4928 z)
    (drv139_6 z hz) (drv897_6 z hz)

theorem drv898_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n898 (Function.update z (7 : Fin 8) t))
      (n4930 z) (z 7) :=
  update_mul_at z 7 n139 n897 (n406 z) (n4928 z)
    (drv139_7 z hz) (drv897_7 z hz)

theorem drv899_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n899 (Function.update z (0 : Fin 8) t))
      (n4626 z) (z 0) :=
  (drv894_0 z hz).add (drv898_0 z hz)

theorem drv899_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n899 (Function.update z (1 : Fin 8) t))
      (n4675 z) (z 1) :=
  (drv894_1 z hz).add (drv898_1 z hz)

theorem drv899_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n899 (Function.update z (2 : Fin 8) t))
      (n4724 z) (z 2) :=
  (drv894_2 z hz).add (drv898_2 z hz)

theorem drv899_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n899 (Function.update z (3 : Fin 8) t))
      (n4796 z) (z 3) :=
  (drv894_3 z hz).add (drv898_3 z hz)

theorem drv899_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n899 (Function.update z (4 : Fin 8) t))
      (n4901 z) (z 4) :=
  (drv894_4 z hz).add (drv898_4 z hz)

theorem drv899_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n899 (Function.update z (5 : Fin 8) t))
      (n4931 z) (z 5) :=
  (drv894_5 z hz).add (drv898_5 z hz)

theorem drv899_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n899 (Function.update z (6 : Fin 8) t))
      (n4931 z) (z 6) :=
  (drv894_6 z hz).add (drv898_6 z hz)

theorem drv899_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n899 (Function.update z (7 : Fin 8) t))
      (n4931 z) (z 7) :=
  (drv894_7 z hz).add (drv898_7 z hz)

theorem drv900_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n900 (Function.update z (0 : Fin 8) t))
      (n4627 z) (z 0) :=
  (drv888_0 z hz).add (drv899_0 z hz)

theorem drv900_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n900 (Function.update z (1 : Fin 8) t))
      (n4676 z) (z 1) :=
  (drv888_1 z hz).add (drv899_1 z hz)

theorem drv900_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n900 (Function.update z (2 : Fin 8) t))
      (n4725 z) (z 2) :=
  (drv888_2 z hz).add (drv899_2 z hz)

theorem drv900_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n900 (Function.update z (3 : Fin 8) t))
      (n4797 z) (z 3) :=
  (drv888_3 z hz).add (drv899_3 z hz)

theorem drv900_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n900 (Function.update z (4 : Fin 8) t))
      (n4902 z) (z 4) :=
  (drv888_4 z hz).add (drv899_4 z hz)

theorem drv900_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n900 (Function.update z (5 : Fin 8) t))
      (n4932 z) (z 5) :=
  (drv888_5 z hz).add (drv899_5 z hz)

theorem drv900_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n900 (Function.update z (6 : Fin 8) t))
      (n4932 z) (z 6) :=
  (drv888_6 z hz).add (drv899_6 z hz)

theorem drv900_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n900 (Function.update z (7 : Fin 8) t))
      (n4932 z) (z 7) :=
  (drv888_7 z hz).add (drv899_7 z hz)

theorem drv901_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n901 (Function.update z (0 : Fin 8) t))
      (n4629 z) (z 0) :=
  update_mul_at z 0 n7 n900 (n147 z) (n4627 z)
    (drv7_0 z hz) (drv900_0 z hz)

theorem drv901_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n901 (Function.update z (1 : Fin 8) t))
      (n4678 z) (z 1) :=
  update_mul_at z 1 n7 n900 (n147 z) (n4676 z)
    (drv7_1 z hz) (drv900_1 z hz)

theorem drv901_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n901 (Function.update z (2 : Fin 8) t))
      (n4727 z) (z 2) :=
  update_mul_at z 2 n7 n900 (n147 z) (n4725 z)
    (drv7_2 z hz) (drv900_2 z hz)

theorem drv901_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n901 (Function.update z (3 : Fin 8) t))
      (n4799 z) (z 3) :=
  update_mul_at z 3 n7 n900 (n147 z) (n4797 z)
    (drv7_3 z hz) (drv900_3 z hz)

theorem drv901_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n901 (Function.update z (4 : Fin 8) t))
      (n4904 z) (z 4) :=
  update_mul_at z 4 n7 n900 (n147 z) (n4902 z)
    (drv7_4 z hz) (drv900_4 z hz)

theorem drv901_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n901 (Function.update z (5 : Fin 8) t))
      (n4934 z) (z 5) :=
  update_mul_at z 5 n7 n900 (n147 z) (n4932 z)
    (drv7_5 z hz) (drv900_5 z hz)

theorem drv901_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n901 (Function.update z (6 : Fin 8) t))
      (n4934 z) (z 6) :=
  update_mul_at z 6 n7 n900 (n147 z) (n4932 z)
    (drv7_6 z hz) (drv900_6 z hz)

theorem drv901_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n901 (Function.update z (7 : Fin 8) t))
      (n4944 z) (z 7) :=
  update_mul_at z 7 n7 n900 (n10 z) (n4932 z)
    (drv7_7 z hz) (drv900_7 z hz)

theorem drv902_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n902 (Function.update z (0 : Fin 8) t))
      (n4630 z) (z 0) :=
  (drv841_0 z hz).add (drv901_0 z hz)

theorem drv902_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n902 (Function.update z (1 : Fin 8) t))
      (n4679 z) (z 1) :=
  (drv841_1 z hz).add (drv901_1 z hz)

theorem drv902_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n902 (Function.update z (2 : Fin 8) t))
      (n4728 z) (z 2) :=
  (drv841_2 z hz).add (drv901_2 z hz)

theorem drv902_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n902 (Function.update z (3 : Fin 8) t))
      (n4800 z) (z 3) :=
  (drv841_3 z hz).add (drv901_3 z hz)

theorem drv902_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n902 (Function.update z (4 : Fin 8) t))
      (n4905 z) (z 4) :=
  (drv841_4 z hz).add (drv901_4 z hz)

theorem drv902_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n902 (Function.update z (5 : Fin 8) t))
      (n4935 z) (z 5) :=
  (drv841_5 z hz).add (drv901_5 z hz)

theorem drv902_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n902 (Function.update z (6 : Fin 8) t))
      (n4940 z) (z 6) :=
  (drv841_6 z hz).add (drv901_6 z hz)

theorem drv902_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n902 (Function.update z (7 : Fin 8) t))
      (n4945 z) (z 7) :=
  (drv841_7 z hz).add (drv901_7 z hz)

theorem drv903_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n903 (Function.update z (0 : Fin 8) t))
      (n4631 z) (z 0) :=
  (drv902_0 z hz).add (drv31_0 z hz)

theorem drv903_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n903 (Function.update z (1 : Fin 8) t))
      (n4680 z) (z 1) :=
  (drv902_1 z hz).add (drv31_1 z hz)

theorem drv903_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n903 (Function.update z (2 : Fin 8) t))
      (n4729 z) (z 2) :=
  (drv902_2 z hz).add (drv31_2 z hz)

theorem drv903_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n903 (Function.update z (3 : Fin 8) t))
      (n4801 z) (z 3) :=
  (drv902_3 z hz).add (drv31_3 z hz)

theorem drv903_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n903 (Function.update z (4 : Fin 8) t))
      (n4906 z) (z 4) :=
  (drv902_4 z hz).add (drv31_4 z hz)

theorem drv903_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n903 (Function.update z (5 : Fin 8) t))
      (n4936 z) (z 5) :=
  (drv902_5 z hz).add (drv31_5 z hz)

theorem drv903_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n903 (Function.update z (6 : Fin 8) t))
      (n4941 z) (z 6) :=
  (drv902_6 z hz).add (drv31_6 z hz)

theorem drv903_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n903 (Function.update z (7 : Fin 8) t))
      (n4946 z) (z 7) :=
  (drv902_7 z hz).add (drv31_7 z hz)

theorem drv4947_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4947 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n4947, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((591042789174583 / 10000000000000000) : ℚ) : ℝ)

theorem drv4947_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4947 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n4947, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((591042789174583 / 10000000000000000) : ℚ) : ℝ)

theorem drv4947_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4947 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n4947, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((591042789174583 / 10000000000000000) : ℚ) : ℝ)

theorem drv4947_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4947 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n4947, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((591042789174583 / 10000000000000000) : ℚ) : ℝ)

theorem drv4947_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4947 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n4947, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((591042789174583 / 10000000000000000) : ℚ) : ℝ)

theorem drv4947_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4947 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n4947, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((591042789174583 / 10000000000000000) : ℚ) : ℝ)

theorem drv4947_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4947 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n4947, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((591042789174583 / 10000000000000000) : ℚ) : ℝ)

theorem drv4947_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4947 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n4947, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((591042789174583 / 10000000000000000) : ℚ) : ℝ)

theorem drv4948_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4948 (Function.update z (0 : Fin 8) t))
      (n5120 z) (z 0) :=
  update_mul_at z 0 n4947 n77 (n147 z) (n244 z)
    (drv4947_0 z hz) (drv77_0 z hz)

theorem drv4948_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4948 (Function.update z (1 : Fin 8) t))
      (n5148 z) (z 1) :=
  update_mul_at z 1 n4947 n77 (n147 z) (n489 z)
    (drv4947_1 z hz) (drv77_1 z hz)

theorem drv4948_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4948 (Function.update z (2 : Fin 8) t))
      (n5174 z) (z 2) :=
  update_mul_at z 2 n4947 n77 (n147 z) (n618 z)
    (drv4947_2 z hz) (drv77_2 z hz)

theorem drv4948_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4948 (Function.update z (3 : Fin 8) t))
      (n5200 z) (z 3) :=
  update_mul_at z 3 n4947 n77 (n147 z) (n716 z)
    (drv4947_3 z hz) (drv77_3 z hz)

theorem drv4948_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4948 (Function.update z (4 : Fin 8) t))
      (n5200 z) (z 4) :=
  update_mul_at z 4 n4947 n77 (n147 z) (n716 z)
    (drv4947_4 z hz) (drv77_4 z hz)

theorem drv4948_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4948 (Function.update z (5 : Fin 8) t))
      (n5200 z) (z 5) :=
  update_mul_at z 5 n4947 n77 (n147 z) (n716 z)
    (drv4947_5 z hz) (drv77_5 z hz)

theorem drv4948_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4948 (Function.update z (6 : Fin 8) t))
      (n5200 z) (z 6) :=
  update_mul_at z 6 n4947 n77 (n147 z) (n716 z)
    (drv4947_6 z hz) (drv77_6 z hz)

theorem drv4948_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4948 (Function.update z (7 : Fin 8) t))
      (n5200 z) (z 7) :=
  update_mul_at z 7 n4947 n77 (n147 z) (n716 z)
    (drv4947_7 z hz) (drv77_7 z hz)

theorem drv4949_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4949 (Function.update z (0 : Fin 8) t))
      (n5121 z) (z 0) :=
  (drv147_0 z hz).add (drv4948_0 z hz)

theorem drv4949_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4949 (Function.update z (1 : Fin 8) t))
      (n5149 z) (z 1) :=
  (drv147_1 z hz).add (drv4948_1 z hz)

theorem drv4949_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4949 (Function.update z (2 : Fin 8) t))
      (n5175 z) (z 2) :=
  (drv147_2 z hz).add (drv4948_2 z hz)

theorem drv4949_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4949 (Function.update z (3 : Fin 8) t))
      (n5201 z) (z 3) :=
  (drv147_3 z hz).add (drv4948_3 z hz)

theorem drv4949_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4949 (Function.update z (4 : Fin 8) t))
      (n5201 z) (z 4) :=
  (drv147_4 z hz).add (drv4948_4 z hz)

theorem drv4949_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4949 (Function.update z (5 : Fin 8) t))
      (n5201 z) (z 5) :=
  (drv147_5 z hz).add (drv4948_5 z hz)

theorem drv4949_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4949 (Function.update z (6 : Fin 8) t))
      (n5201 z) (z 6) :=
  (drv147_6 z hz).add (drv4948_6 z hz)

theorem drv4949_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4949 (Function.update z (7 : Fin 8) t))
      (n5201 z) (z 7) :=
  (drv147_7 z hz).add (drv4948_7 z hz)

theorem drv4950_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4950 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n4950, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((3296128224880413 / 10000000000000000) : ℚ) : ℝ)

theorem drv4950_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4950 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n4950, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((3296128224880413 / 10000000000000000) : ℚ) : ℝ)

theorem drv4950_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4950 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n4950, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((3296128224880413 / 10000000000000000) : ℚ) : ℝ)

theorem drv4950_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4950 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n4950, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((3296128224880413 / 10000000000000000) : ℚ) : ℝ)

theorem drv4950_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4950 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n4950, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((3296128224880413 / 10000000000000000) : ℚ) : ℝ)

theorem drv4950_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4950 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n4950, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((3296128224880413 / 10000000000000000) : ℚ) : ℝ)

theorem drv4950_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4950 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n4950, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((3296128224880413 / 10000000000000000) : ℚ) : ℝ)

theorem drv4950_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4950 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n4950, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((3296128224880413 / 10000000000000000) : ℚ) : ℝ)

theorem drv4951_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4951 (Function.update z (0 : Fin 8) t))
      (n5124 z) (z 0) :=
  update_mul_at z 0 n4950 n95 (n147 z) (n304 z)
    (drv4950_0 z hz) (drv95_0 z hz)

theorem drv4951_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4951 (Function.update z (1 : Fin 8) t))
      (n5151 z) (z 1) :=
  update_mul_at z 1 n4950 n95 (n147 z) (n511 z)
    (drv4950_1 z hz) (drv95_1 z hz)

theorem drv4951_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4951 (Function.update z (2 : Fin 8) t))
      (n5177 z) (z 2) :=
  update_mul_at z 2 n4950 n95 (n147 z) (n647 z)
    (drv4950_2 z hz) (drv95_2 z hz)

theorem drv4951_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4951 (Function.update z (3 : Fin 8) t))
      (n5203 z) (z 3) :=
  update_mul_at z 3 n4950 n95 (n147 z) (n753 z)
    (drv4950_3 z hz) (drv95_3 z hz)

theorem drv4951_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4951 (Function.update z (4 : Fin 8) t))
      (n5226 z) (z 4) :=
  update_mul_at z 4 n4950 n95 (n147 z) (n839 z)
    (drv4950_4 z hz) (drv95_4 z hz)

theorem drv4951_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4951 (Function.update z (5 : Fin 8) t))
      (n5151 z) (z 5) :=
  update_mul_at z 5 n4950 n95 (n147 z) (n511 z)
    (drv4950_5 z hz) (drv95_5 z hz)

theorem drv4951_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4951 (Function.update z (6 : Fin 8) t))
      (n5151 z) (z 6) :=
  update_mul_at z 6 n4950 n95 (n147 z) (n511 z)
    (drv4950_6 z hz) (drv95_6 z hz)

theorem drv4951_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4951 (Function.update z (7 : Fin 8) t))
      (n5151 z) (z 7) :=
  update_mul_at z 7 n4950 n95 (n147 z) (n511 z)
    (drv4950_7 z hz) (drv95_7 z hz)

theorem drv4952_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4952 (Function.update z (0 : Fin 8) t))
      (n5125 z) (z 0) :=
  (drv4949_0 z hz).add (drv4951_0 z hz)

theorem drv4952_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4952 (Function.update z (1 : Fin 8) t))
      (n5152 z) (z 1) :=
  (drv4949_1 z hz).add (drv4951_1 z hz)

theorem drv4952_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4952 (Function.update z (2 : Fin 8) t))
      (n5178 z) (z 2) :=
  (drv4949_2 z hz).add (drv4951_2 z hz)

theorem drv4952_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4952 (Function.update z (3 : Fin 8) t))
      (n5204 z) (z 3) :=
  (drv4949_3 z hz).add (drv4951_3 z hz)

theorem drv4952_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4952 (Function.update z (4 : Fin 8) t))
      (n5227 z) (z 4) :=
  (drv4949_4 z hz).add (drv4951_4 z hz)

theorem drv4952_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4952 (Function.update z (5 : Fin 8) t))
      (n5248 z) (z 5) :=
  (drv4949_5 z hz).add (drv4951_5 z hz)

theorem drv4952_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4952 (Function.update z (6 : Fin 8) t))
      (n5248 z) (z 6) :=
  (drv4949_6 z hz).add (drv4951_6 z hz)

theorem drv4952_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4952 (Function.update z (7 : Fin 8) t))
      (n5248 z) (z 7) :=
  (drv4949_7 z hz).add (drv4951_7 z hz)

theorem drv4953_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4953 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n4953, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((879708499619969 / 10000000000000000) : ℚ) : ℝ)

theorem drv4953_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4953 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n4953, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((879708499619969 / 10000000000000000) : ℚ) : ℝ)

theorem drv4953_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4953 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n4953, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((879708499619969 / 10000000000000000) : ℚ) : ℝ)

theorem drv4953_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4953 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n4953, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((879708499619969 / 10000000000000000) : ℚ) : ℝ)

theorem drv4953_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4953 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n4953, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((879708499619969 / 10000000000000000) : ℚ) : ℝ)

theorem drv4953_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4953 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n4953, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((879708499619969 / 10000000000000000) : ℚ) : ℝ)

theorem drv4953_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4953 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n4953, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((879708499619969 / 10000000000000000) : ℚ) : ℝ)

theorem drv4953_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4953 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n4953, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((879708499619969 / 10000000000000000) : ℚ) : ℝ)

theorem drv4954_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4954 (Function.update z (0 : Fin 8) t))
      (n5128 z) (z 0) :=
  update_mul_at z 0 n4953 n146 (n147 z) (n418 z)
    (drv4953_0 z hz) (drv146_0 z hz)

theorem drv4954_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4954 (Function.update z (1 : Fin 8) t))
      (n5154 z) (z 1) :=
  update_mul_at z 1 n4953 n146 (n147 z) (n572 z)
    (drv4953_1 z hz) (drv146_1 z hz)

theorem drv4954_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4954 (Function.update z (2 : Fin 8) t))
      (n5180 z) (z 2) :=
  update_mul_at z 2 n4953 n146 (n147 z) (n708 z)
    (drv4953_2 z hz) (drv146_2 z hz)

theorem drv4954_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4954 (Function.update z (3 : Fin 8) t))
      (n5206 z) (z 3) :=
  update_mul_at z 3 n4953 n146 (n147 z) (n826 z)
    (drv4953_3 z hz) (drv146_3 z hz)

theorem drv4954_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4954 (Function.update z (4 : Fin 8) t))
      (n5229 z) (z 4) :=
  update_mul_at z 4 n4953 n146 (n147 z) (n900 z)
    (drv4953_4 z hz) (drv146_4 z hz)

theorem drv4954_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4954 (Function.update z (5 : Fin 8) t))
      (n5250 z) (z 5) :=
  update_mul_at z 5 n4953 n146 (n147 z) (n917 z)
    (drv4953_5 z hz) (drv146_5 z hz)

theorem drv4954_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4954 (Function.update z (6 : Fin 8) t))
      (n5250 z) (z 6) :=
  update_mul_at z 6 n4953 n146 (n147 z) (n917 z)
    (drv4953_6 z hz) (drv146_6 z hz)

theorem drv4954_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4954 (Function.update z (7 : Fin 8) t))
      (n5250 z) (z 7) :=
  update_mul_at z 7 n4953 n146 (n147 z) (n917 z)
    (drv4953_7 z hz) (drv146_7 z hz)

theorem drv4955_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4955 (Function.update z (0 : Fin 8) t))
      (n5129 z) (z 0) :=
  (drv4952_0 z hz).add (drv4954_0 z hz)

theorem drv4955_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4955 (Function.update z (1 : Fin 8) t))
      (n5155 z) (z 1) :=
  (drv4952_1 z hz).add (drv4954_1 z hz)

theorem drv4955_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4955 (Function.update z (2 : Fin 8) t))
      (n5181 z) (z 2) :=
  (drv4952_2 z hz).add (drv4954_2 z hz)

theorem drv4955_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4955 (Function.update z (3 : Fin 8) t))
      (n5207 z) (z 3) :=
  (drv4952_3 z hz).add (drv4954_3 z hz)

theorem drv4955_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4955 (Function.update z (4 : Fin 8) t))
      (n5230 z) (z 4) :=
  (drv4952_4 z hz).add (drv4954_4 z hz)

theorem drv4955_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4955 (Function.update z (5 : Fin 8) t))
      (n5251 z) (z 5) :=
  (drv4952_5 z hz).add (drv4954_5 z hz)

theorem drv4955_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4955 (Function.update z (6 : Fin 8) t))
      (n5251 z) (z 6) :=
  (drv4952_6 z hz).add (drv4954_6 z hz)

theorem drv4955_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4955 (Function.update z (7 : Fin 8) t))
      (n5251 z) (z 7) :=
  (drv4952_7 z hz).add (drv4954_7 z hz)

theorem drv4956_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4956 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n4956, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-47235636814071717 / 10000000000000000) : ℚ) : ℝ)

theorem drv4956_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4956 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n4956, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-47235636814071717 / 10000000000000000) : ℚ) : ℝ)

theorem drv4956_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4956 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n4956, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-47235636814071717 / 10000000000000000) : ℚ) : ℝ)

theorem drv4956_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4956 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n4956, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-47235636814071717 / 10000000000000000) : ℚ) : ℝ)

theorem drv4956_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4956 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n4956, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-47235636814071717 / 10000000000000000) : ℚ) : ℝ)

theorem drv4956_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4956 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n4956, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-47235636814071717 / 10000000000000000) : ℚ) : ℝ)

theorem drv4956_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4956 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n4956, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-47235636814071717 / 10000000000000000) : ℚ) : ℝ)

theorem drv4956_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4956 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n4956, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-47235636814071717 / 10000000000000000) : ℚ) : ℝ)

theorem drv4957_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4957 (Function.update z (0 : Fin 8) t))
      (n5131 z) (z 0) :=
  update_mul_at z 0 n4956 n421 (n147 z) (n1369 z)
    (drv4956_0 z hz) (drv421_0 z hz)

theorem drv4957_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4957 (Function.update z (1 : Fin 8) t))
      (n5157 z) (z 1) :=
  update_mul_at z 1 n4956 n421 (n147 z) (n1650 z)
    (drv4956_1 z hz) (drv421_1 z hz)

theorem drv4957_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4957 (Function.update z (2 : Fin 8) t))
      (n5183 z) (z 2) :=
  update_mul_at z 2 n4956 n421 (n147 z) (n1907 z)
    (drv4956_2 z hz) (drv421_2 z hz)

theorem drv4957_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4957 (Function.update z (3 : Fin 8) t))
      (n5209 z) (z 3) :=
  update_mul_at z 3 n4956 n421 (n147 z) (n2134 z)
    (drv4956_3 z hz) (drv421_3 z hz)

theorem drv4957_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4957 (Function.update z (4 : Fin 8) t))
      (n5232 z) (z 4) :=
  update_mul_at z 4 n4956 n421 (n147 z) (n2275 z)
    (drv4956_4 z hz) (drv421_4 z hz)

theorem drv4957_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4957 (Function.update z (5 : Fin 8) t))
      (n5253 z) (z 5) :=
  update_mul_at z 5 n4956 n421 (n147 z) (n2312 z)
    (drv4956_5 z hz) (drv421_5 z hz)

theorem drv4957_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4957 (Function.update z (6 : Fin 8) t))
      (n5270 z) (z 6) :=
  update_mul_at z 6 n4956 n421 (n147 z) (n2317 z)
    (drv4956_6 z hz) (drv421_6 z hz)

theorem drv4957_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4957 (Function.update z (7 : Fin 8) t))
      (n5287 z) (z 7) :=
  update_mul_at z 7 n4956 n421 (n147 z) (n2322 z)
    (drv4956_7 z hz) (drv421_7 z hz)

theorem drv4958_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4958 (Function.update z (0 : Fin 8) t))
      (n5132 z) (z 0) :=
  (drv4955_0 z hz).add (drv4957_0 z hz)

theorem drv4958_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4958 (Function.update z (1 : Fin 8) t))
      (n5158 z) (z 1) :=
  (drv4955_1 z hz).add (drv4957_1 z hz)

theorem drv4958_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4958 (Function.update z (2 : Fin 8) t))
      (n5184 z) (z 2) :=
  (drv4955_2 z hz).add (drv4957_2 z hz)

theorem drv4958_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4958 (Function.update z (3 : Fin 8) t))
      (n5210 z) (z 3) :=
  (drv4955_3 z hz).add (drv4957_3 z hz)

theorem drv4958_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4958 (Function.update z (4 : Fin 8) t))
      (n5233 z) (z 4) :=
  (drv4955_4 z hz).add (drv4957_4 z hz)

theorem drv4958_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4958 (Function.update z (5 : Fin 8) t))
      (n5254 z) (z 5) :=
  (drv4955_5 z hz).add (drv4957_5 z hz)

theorem drv4958_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4958 (Function.update z (6 : Fin 8) t))
      (n5271 z) (z 6) :=
  (drv4955_6 z hz).add (drv4957_6 z hz)

theorem drv4958_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4958 (Function.update z (7 : Fin 8) t))
      (n5288 z) (z 7) :=
  (drv4955_7 z hz).add (drv4957_7 z hz)

theorem drv4959_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4959 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n4959, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((7217756757408231 / 5000000000000000) : ℚ) : ℝ)

theorem drv4959_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4959 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n4959, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((7217756757408231 / 5000000000000000) : ℚ) : ℝ)

theorem drv4959_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4959 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n4959, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((7217756757408231 / 5000000000000000) : ℚ) : ℝ)

theorem drv4959_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4959 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n4959, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((7217756757408231 / 5000000000000000) : ℚ) : ℝ)

theorem drv4959_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4959 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n4959, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((7217756757408231 / 5000000000000000) : ℚ) : ℝ)

theorem drv4959_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4959 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n4959, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((7217756757408231 / 5000000000000000) : ℚ) : ℝ)

theorem drv4959_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4959 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n4959, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((7217756757408231 / 5000000000000000) : ℚ) : ℝ)

theorem drv4959_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4959 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n4959, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((7217756757408231 / 5000000000000000) : ℚ) : ℝ)

theorem drv4960_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4960 (Function.update z (0 : Fin 8) t))
      (n5134 z) (z 0) :=
  update_mul_at z 0 n4959 n575 (n147 z) (n2535 z)
    (drv4959_0 z hz) (drv575_0 z hz)

theorem drv4960_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4960 (Function.update z (1 : Fin 8) t))
      (n5160 z) (z 1) :=
  update_mul_at z 1 n4959 n575 (n147 z) (n2756 z)
    (drv4959_1 z hz) (drv575_1 z hz)

theorem drv4960_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4960 (Function.update z (2 : Fin 8) t))
      (n5186 z) (z 2) :=
  update_mul_at z 2 n4959 n575 (n147 z) (n2921 z)
    (drv4959_2 z hz) (drv575_2 z hz)

theorem drv4960_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4960 (Function.update z (3 : Fin 8) t))
      (n5212 z) (z 3) :=
  update_mul_at z 3 n4959 n575 (n147 z) (n3022 z)
    (drv4959_3 z hz) (drv575_3 z hz)

theorem drv4960_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4960 (Function.update z (4 : Fin 8) t))
      (n5235 z) (z 4) :=
  update_mul_at z 4 n4959 n575 (n147 z) (n3081 z)
    (drv4959_4 z hz) (drv575_4 z hz)

theorem drv4960_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4960 (Function.update z (5 : Fin 8) t))
      (n5256 z) (z 5) :=
  update_mul_at z 5 n4959 n575 (n147 z) (n3111 z)
    (drv4959_5 z hz) (drv575_5 z hz)

theorem drv4960_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4960 (Function.update z (6 : Fin 8) t))
      (n5273 z) (z 6) :=
  update_mul_at z 6 n4959 n575 (n147 z) (n3116 z)
    (drv4959_6 z hz) (drv575_6 z hz)

theorem drv4960_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4960 (Function.update z (7 : Fin 8) t))
      (n5290 z) (z 7) :=
  update_mul_at z 7 n4959 n575 (n147 z) (n3121 z)
    (drv4959_7 z hz) (drv575_7 z hz)

theorem drv4961_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4961 (Function.update z (0 : Fin 8) t))
      (n5135 z) (z 0) :=
  (drv4958_0 z hz).add (drv4960_0 z hz)

theorem drv4961_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4961 (Function.update z (1 : Fin 8) t))
      (n5161 z) (z 1) :=
  (drv4958_1 z hz).add (drv4960_1 z hz)

theorem drv4961_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4961 (Function.update z (2 : Fin 8) t))
      (n5187 z) (z 2) :=
  (drv4958_2 z hz).add (drv4960_2 z hz)

theorem drv4961_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4961 (Function.update z (3 : Fin 8) t))
      (n5213 z) (z 3) :=
  (drv4958_3 z hz).add (drv4960_3 z hz)

theorem drv4961_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4961 (Function.update z (4 : Fin 8) t))
      (n5236 z) (z 4) :=
  (drv4958_4 z hz).add (drv4960_4 z hz)

theorem drv4961_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4961 (Function.update z (5 : Fin 8) t))
      (n5257 z) (z 5) :=
  (drv4958_5 z hz).add (drv4960_5 z hz)

theorem drv4961_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4961 (Function.update z (6 : Fin 8) t))
      (n5274 z) (z 6) :=
  (drv4958_6 z hz).add (drv4960_6 z hz)

theorem drv4961_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4961 (Function.update z (7 : Fin 8) t))
      (n5291 z) (z 7) :=
  (drv4958_7 z hz).add (drv4960_7 z hz)

theorem drv4962_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4962 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n4962, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((7834407624868611 / 5000000000000000) : ℚ) : ℝ)

theorem drv4962_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4962 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n4962, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((7834407624868611 / 5000000000000000) : ℚ) : ℝ)

theorem drv4962_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4962 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n4962, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((7834407624868611 / 5000000000000000) : ℚ) : ℝ)

theorem drv4962_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4962 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n4962, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((7834407624868611 / 5000000000000000) : ℚ) : ℝ)

theorem drv4962_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4962 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n4962, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((7834407624868611 / 5000000000000000) : ℚ) : ℝ)

theorem drv4962_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4962 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n4962, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((7834407624868611 / 5000000000000000) : ℚ) : ℝ)

theorem drv4962_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4962 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n4962, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((7834407624868611 / 5000000000000000) : ℚ) : ℝ)

theorem drv4962_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4962 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n4962, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((7834407624868611 / 5000000000000000) : ℚ) : ℝ)

theorem drv4963_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4963 (Function.update z (0 : Fin 8) t))
      (n5137 z) (z 0) :=
  update_mul_at z 0 n4962 n711 (n147 z) (n3314 z)
    (drv4962_0 z hz) (drv711_0 z hz)

theorem drv4963_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4963 (Function.update z (1 : Fin 8) t))
      (n5163 z) (z 1) :=
  update_mul_at z 1 n4962 n711 (n147 z) (n3465 z)
    (drv4962_1 z hz) (drv711_1 z hz)

theorem drv4963_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4963 (Function.update z (2 : Fin 8) t))
      (n5189 z) (z 2) :=
  update_mul_at z 2 n4962 n711 (n147 z) (n3668 z)
    (drv4962_2 z hz) (drv711_2 z hz)

theorem drv4963_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4963 (Function.update z (3 : Fin 8) t))
      (n5215 z) (z 3) :=
  update_mul_at z 3 n4962 n711 (n147 z) (n3774 z)
    (drv4962_3 z hz) (drv711_3 z hz)

theorem drv4963_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4963 (Function.update z (4 : Fin 8) t))
      (n5238 z) (z 4) :=
  update_mul_at z 4 n4962 n711 (n147 z) (n3833 z)
    (drv4962_4 z hz) (drv711_4 z hz)

theorem drv4963_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4963 (Function.update z (5 : Fin 8) t))
      (n5259 z) (z 5) :=
  update_mul_at z 5 n4962 n711 (n147 z) (n3863 z)
    (drv4962_5 z hz) (drv711_5 z hz)

theorem drv4963_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4963 (Function.update z (6 : Fin 8) t))
      (n5276 z) (z 6) :=
  update_mul_at z 6 n4962 n711 (n147 z) (n3868 z)
    (drv4962_6 z hz) (drv711_6 z hz)

theorem drv4963_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4963 (Function.update z (7 : Fin 8) t))
      (n5293 z) (z 7) :=
  update_mul_at z 7 n4962 n711 (n147 z) (n3873 z)
    (drv4962_7 z hz) (drv711_7 z hz)

theorem drv4964_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4964 (Function.update z (0 : Fin 8) t))
      (n5138 z) (z 0) :=
  (drv4961_0 z hz).add (drv4963_0 z hz)

theorem drv4964_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4964 (Function.update z (1 : Fin 8) t))
      (n5164 z) (z 1) :=
  (drv4961_1 z hz).add (drv4963_1 z hz)

theorem drv4964_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4964 (Function.update z (2 : Fin 8) t))
      (n5190 z) (z 2) :=
  (drv4961_2 z hz).add (drv4963_2 z hz)

theorem drv4964_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4964 (Function.update z (3 : Fin 8) t))
      (n5216 z) (z 3) :=
  (drv4961_3 z hz).add (drv4963_3 z hz)

theorem drv4964_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4964 (Function.update z (4 : Fin 8) t))
      (n5239 z) (z 4) :=
  (drv4961_4 z hz).add (drv4963_4 z hz)

theorem drv4964_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4964 (Function.update z (5 : Fin 8) t))
      (n5260 z) (z 5) :=
  (drv4961_5 z hz).add (drv4963_5 z hz)

theorem drv4964_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4964 (Function.update z (6 : Fin 8) t))
      (n5277 z) (z 6) :=
  (drv4961_6 z hz).add (drv4963_6 z hz)

theorem drv4964_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4964 (Function.update z (7 : Fin 8) t))
      (n5294 z) (z 7) :=
  (drv4961_7 z hz).add (drv4963_7 z hz)

theorem drv4965_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4965 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n4965, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-17491141820736197 / 10000000000000000) : ℚ) : ℝ)

theorem drv4965_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4965 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n4965, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-17491141820736197 / 10000000000000000) : ℚ) : ℝ)

theorem drv4965_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4965 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n4965, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-17491141820736197 / 10000000000000000) : ℚ) : ℝ)

theorem drv4965_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4965 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n4965, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-17491141820736197 / 10000000000000000) : ℚ) : ℝ)

theorem drv4965_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4965 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n4965, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-17491141820736197 / 10000000000000000) : ℚ) : ℝ)

theorem drv4965_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4965 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n4965, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-17491141820736197 / 10000000000000000) : ℚ) : ℝ)

theorem drv4965_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4965 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n4965, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-17491141820736197 / 10000000000000000) : ℚ) : ℝ)

theorem drv4965_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4965 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n4965, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-17491141820736197 / 10000000000000000) : ℚ) : ℝ)

theorem drv4966_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4966 (Function.update z (0 : Fin 8) t))
      (n5140 z) (z 0) :=
  update_mul_at z 0 n4965 n829 (n147 z) (n4040 z)
    (drv4965_0 z hz) (drv829_0 z hz)

theorem drv4966_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4966 (Function.update z (1 : Fin 8) t))
      (n5166 z) (z 1) :=
  update_mul_at z 1 n4965 n829 (n147 z) (n4130 z)
    (drv4965_1 z hz) (drv829_1 z hz)

theorem drv4966_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4966 (Function.update z (2 : Fin 8) t))
      (n5192 z) (z 2) :=
  update_mul_at z 2 n4965 n829 (n147 z) (n4222 z)
    (drv4965_2 z hz) (drv829_2 z hz)

theorem drv4966_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4966 (Function.update z (3 : Fin 8) t))
      (n5218 z) (z 3) :=
  update_mul_at z 3 n4965 n829 (n147 z) (n4396 z)
    (drv4965_3 z hz) (drv829_3 z hz)

theorem drv4966_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4966 (Function.update z (4 : Fin 8) t))
      (n5241 z) (z 4) :=
  update_mul_at z 4 n4965 n829 (n147 z) (n4485 z)
    (drv4965_4 z hz) (drv829_4 z hz)

theorem drv4966_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4966 (Function.update z (5 : Fin 8) t))
      (n5262 z) (z 5) :=
  update_mul_at z 5 n4965 n829 (n147 z) (n4518 z)
    (drv4965_5 z hz) (drv829_5 z hz)

theorem drv4966_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4966 (Function.update z (6 : Fin 8) t))
      (n5279 z) (z 6) :=
  update_mul_at z 6 n4965 n829 (n147 z) (n4523 z)
    (drv4965_6 z hz) (drv829_6 z hz)

theorem drv4966_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4966 (Function.update z (7 : Fin 8) t))
      (n5296 z) (z 7) :=
  update_mul_at z 7 n4965 n829 (n147 z) (n4528 z)
    (drv4965_7 z hz) (drv829_7 z hz)

theorem drv4967_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4967 (Function.update z (0 : Fin 8) t))
      (n5141 z) (z 0) :=
  (drv4964_0 z hz).add (drv4966_0 z hz)

theorem drv4967_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4967 (Function.update z (1 : Fin 8) t))
      (n5167 z) (z 1) :=
  (drv4964_1 z hz).add (drv4966_1 z hz)

theorem drv4967_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4967 (Function.update z (2 : Fin 8) t))
      (n5193 z) (z 2) :=
  (drv4964_2 z hz).add (drv4966_2 z hz)

theorem drv4967_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4967 (Function.update z (3 : Fin 8) t))
      (n5219 z) (z 3) :=
  (drv4964_3 z hz).add (drv4966_3 z hz)

theorem drv4967_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4967 (Function.update z (4 : Fin 8) t))
      (n5242 z) (z 4) :=
  (drv4964_4 z hz).add (drv4966_4 z hz)

theorem drv4967_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4967 (Function.update z (5 : Fin 8) t))
      (n5263 z) (z 5) :=
  (drv4964_5 z hz).add (drv4966_5 z hz)

theorem drv4967_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4967 (Function.update z (6 : Fin 8) t))
      (n5280 z) (z 6) :=
  (drv4964_6 z hz).add (drv4966_6 z hz)

theorem drv4967_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4967 (Function.update z (7 : Fin 8) t))
      (n5297 z) (z 7) :=
  (drv4964_7 z hz).add (drv4966_7 z hz)

theorem drv4968_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4968 (Function.update z (0 : Fin 8) t))
      (n5143 z) (z 0) :=
  update_mul_at z 0 n147 n903 (n147 z) (n4631 z)
    (drv147_0 z hz) (drv903_0 z hz)

theorem drv4968_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4968 (Function.update z (1 : Fin 8) t))
      (n5169 z) (z 1) :=
  update_mul_at z 1 n147 n903 (n147 z) (n4680 z)
    (drv147_1 z hz) (drv903_1 z hz)

theorem drv4968_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4968 (Function.update z (2 : Fin 8) t))
      (n5195 z) (z 2) :=
  update_mul_at z 2 n147 n903 (n147 z) (n4729 z)
    (drv147_2 z hz) (drv903_2 z hz)

theorem drv4968_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4968 (Function.update z (3 : Fin 8) t))
      (n5221 z) (z 3) :=
  update_mul_at z 3 n147 n903 (n147 z) (n4801 z)
    (drv147_3 z hz) (drv903_3 z hz)

theorem drv4968_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4968 (Function.update z (4 : Fin 8) t))
      (n5244 z) (z 4) :=
  update_mul_at z 4 n147 n903 (n147 z) (n4906 z)
    (drv147_4 z hz) (drv903_4 z hz)

theorem drv4968_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4968 (Function.update z (5 : Fin 8) t))
      (n5265 z) (z 5) :=
  update_mul_at z 5 n147 n903 (n147 z) (n4936 z)
    (drv147_5 z hz) (drv903_5 z hz)

theorem drv4968_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4968 (Function.update z (6 : Fin 8) t))
      (n5282 z) (z 6) :=
  update_mul_at z 6 n147 n903 (n147 z) (n4941 z)
    (drv147_6 z hz) (drv903_6 z hz)

theorem drv4968_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4968 (Function.update z (7 : Fin 8) t))
      (n5299 z) (z 7) :=
  update_mul_at z 7 n147 n903 (n147 z) (n4946 z)
    (drv147_7 z hz) (drv903_7 z hz)

theorem drv4969_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4969 (Function.update z (0 : Fin 8) t))
      (n5144 z) (z 0) :=
  (drv4967_0 z hz).add (drv4968_0 z hz)

theorem drv4969_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4969 (Function.update z (1 : Fin 8) t))
      (n5170 z) (z 1) :=
  (drv4967_1 z hz).add (drv4968_1 z hz)

theorem drv4969_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4969 (Function.update z (2 : Fin 8) t))
      (n5196 z) (z 2) :=
  (drv4967_2 z hz).add (drv4968_2 z hz)

theorem drv4969_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4969 (Function.update z (3 : Fin 8) t))
      (n5222 z) (z 3) :=
  (drv4967_3 z hz).add (drv4968_3 z hz)

theorem drv4969_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4969 (Function.update z (4 : Fin 8) t))
      (n5245 z) (z 4) :=
  (drv4967_4 z hz).add (drv4968_4 z hz)

theorem drv4969_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4969 (Function.update z (5 : Fin 8) t))
      (n5266 z) (z 5) :=
  (drv4967_5 z hz).add (drv4968_5 z hz)

theorem drv4969_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4969 (Function.update z (6 : Fin 8) t))
      (n5283 z) (z 6) :=
  (drv4967_6 z hz).add (drv4968_6 z hz)

theorem drv4969_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4969 (Function.update z (7 : Fin 8) t))
      (n5300 z) (z 7) :=
  (drv4967_7 z hz).add (drv4968_7 z hz)

theorem drv4970_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4970 (Function.update z (0 : Fin 8) t))
      (n5145 z) (z 0) :=
  (drv4969_0 z hz).neg

theorem drv4970_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4970 (Function.update z (1 : Fin 8) t))
      (n5171 z) (z 1) :=
  (drv4969_1 z hz).neg

theorem drv4970_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4970 (Function.update z (2 : Fin 8) t))
      (n5197 z) (z 2) :=
  (drv4969_2 z hz).neg

theorem drv4970_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4970 (Function.update z (3 : Fin 8) t))
      (n5223 z) (z 3) :=
  (drv4969_3 z hz).neg

theorem drv4970_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4970 (Function.update z (4 : Fin 8) t))
      (n5246 z) (z 4) :=
  (drv4969_4 z hz).neg

theorem drv4970_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4970 (Function.update z (5 : Fin 8) t))
      (n5267 z) (z 5) :=
  (drv4969_5 z hz).neg

theorem drv4970_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4970 (Function.update z (6 : Fin 8) t))
      (n5284 z) (z 6) :=
  (drv4969_6 z hz).neg

theorem drv4970_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4970 (Function.update z (7 : Fin 8) t))
      (n5301 z) (z 7) :=
  (drv4969_7 z hz).neg

theorem drv4971_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4971 (Function.update z (0 : Fin 8) t))
      (n5146 z) (z 0) :=
  (drv0_0 z hz).add (drv4970_0 z hz)

theorem drv4971_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4971 (Function.update z (1 : Fin 8) t))
      (n5172 z) (z 1) :=
  (drv0_1 z hz).add (drv4970_1 z hz)

theorem drv4971_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4971 (Function.update z (2 : Fin 8) t))
      (n5198 z) (z 2) :=
  (drv0_2 z hz).add (drv4970_2 z hz)

theorem drv4971_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4971 (Function.update z (3 : Fin 8) t))
      (n5224 z) (z 3) :=
  (drv0_3 z hz).add (drv4970_3 z hz)

theorem drv4971_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4971 (Function.update z (4 : Fin 8) t))
      (n5247 z) (z 4) :=
  (drv0_4 z hz).add (drv4970_4 z hz)

theorem drv4971_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4971 (Function.update z (5 : Fin 8) t))
      (n5268 z) (z 5) :=
  (drv0_5 z hz).add (drv4970_5 z hz)

theorem drv4971_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4971 (Function.update z (6 : Fin 8) t))
      (n5285 z) (z 6) :=
  (drv0_6 z hz).add (drv4970_6 z hz)

theorem drv4971_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4971 (Function.update z (7 : Fin 8) t))
      (n5302 z) (z 7) :=
  (drv0_7 z hz).add (drv4970_7 z hz)

theorem drv4972_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4972 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n4972, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((443168928971689 / 10000000000000000) : ℚ) : ℝ)

theorem drv4972_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4972 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n4972, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((443168928971689 / 10000000000000000) : ℚ) : ℝ)

theorem drv4972_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4972 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n4972, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((443168928971689 / 10000000000000000) : ℚ) : ℝ)

theorem drv4972_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4972 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n4972, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((443168928971689 / 10000000000000000) : ℚ) : ℝ)

theorem drv4972_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4972 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n4972, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((443168928971689 / 10000000000000000) : ℚ) : ℝ)

theorem drv4972_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4972 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n4972, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((443168928971689 / 10000000000000000) : ℚ) : ℝ)

theorem drv4972_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4972 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n4972, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((443168928971689 / 10000000000000000) : ℚ) : ℝ)

theorem drv4972_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4972 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n4972, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((443168928971689 / 10000000000000000) : ℚ) : ℝ)

theorem drv4973_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4973 (Function.update z (0 : Fin 8) t))
      (n5304 z) (z 0) :=
  update_mul_at z 0 n4972 n77 (n147 z) (n244 z)
    (drv4972_0 z hz) (drv77_0 z hz)

theorem drv4973_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4973 (Function.update z (1 : Fin 8) t))
      (n5328 z) (z 1) :=
  update_mul_at z 1 n4972 n77 (n147 z) (n489 z)
    (drv4972_1 z hz) (drv77_1 z hz)

theorem drv4973_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4973 (Function.update z (2 : Fin 8) t))
      (n5352 z) (z 2) :=
  update_mul_at z 2 n4972 n77 (n147 z) (n618 z)
    (drv4972_2 z hz) (drv77_2 z hz)

theorem drv4973_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4973 (Function.update z (3 : Fin 8) t))
      (n5376 z) (z 3) :=
  update_mul_at z 3 n4972 n77 (n147 z) (n716 z)
    (drv4972_3 z hz) (drv77_3 z hz)

theorem drv4973_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4973 (Function.update z (4 : Fin 8) t))
      (n5376 z) (z 4) :=
  update_mul_at z 4 n4972 n77 (n147 z) (n716 z)
    (drv4972_4 z hz) (drv77_4 z hz)

theorem drv4973_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4973 (Function.update z (5 : Fin 8) t))
      (n5376 z) (z 5) :=
  update_mul_at z 5 n4972 n77 (n147 z) (n716 z)
    (drv4972_5 z hz) (drv77_5 z hz)

theorem drv4973_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4973 (Function.update z (6 : Fin 8) t))
      (n5376 z) (z 6) :=
  update_mul_at z 6 n4972 n77 (n147 z) (n716 z)
    (drv4972_6 z hz) (drv77_6 z hz)

theorem drv4973_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4973 (Function.update z (7 : Fin 8) t))
      (n5376 z) (z 7) :=
  update_mul_at z 7 n4972 n77 (n147 z) (n716 z)
    (drv4972_7 z hz) (drv77_7 z hz)

theorem drv4974_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4974 (Function.update z (0 : Fin 8) t))
      (n5305 z) (z 0) :=
  (drv147_0 z hz).add (drv4973_0 z hz)

theorem drv4974_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4974 (Function.update z (1 : Fin 8) t))
      (n5329 z) (z 1) :=
  (drv147_1 z hz).add (drv4973_1 z hz)

theorem drv4974_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4974 (Function.update z (2 : Fin 8) t))
      (n5353 z) (z 2) :=
  (drv147_2 z hz).add (drv4973_2 z hz)

theorem drv4974_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4974 (Function.update z (3 : Fin 8) t))
      (n5377 z) (z 3) :=
  (drv147_3 z hz).add (drv4973_3 z hz)

theorem drv4974_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4974 (Function.update z (4 : Fin 8) t))
      (n5377 z) (z 4) :=
  (drv147_4 z hz).add (drv4973_4 z hz)

theorem drv4974_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4974 (Function.update z (5 : Fin 8) t))
      (n5377 z) (z 5) :=
  (drv147_5 z hz).add (drv4973_5 z hz)

theorem drv4974_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4974 (Function.update z (6 : Fin 8) t))
      (n5377 z) (z 6) :=
  (drv147_6 z hz).add (drv4973_6 z hz)

theorem drv4974_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4974 (Function.update z (7 : Fin 8) t))
      (n5377 z) (z 7) :=
  (drv147_7 z hz).add (drv4973_7 z hz)

theorem drv4975_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4975 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n4975, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-2666860470342661 / 2500000000000000) : ℚ) : ℝ)

theorem drv4975_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4975 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n4975, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-2666860470342661 / 2500000000000000) : ℚ) : ℝ)

theorem drv4975_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4975 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n4975, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-2666860470342661 / 2500000000000000) : ℚ) : ℝ)

theorem drv4975_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4975 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n4975, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-2666860470342661 / 2500000000000000) : ℚ) : ℝ)

theorem drv4975_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4975 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n4975, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-2666860470342661 / 2500000000000000) : ℚ) : ℝ)

theorem drv4975_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4975 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n4975, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-2666860470342661 / 2500000000000000) : ℚ) : ℝ)

theorem drv4975_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4975 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n4975, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-2666860470342661 / 2500000000000000) : ℚ) : ℝ)

theorem drv4975_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4975 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n4975, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-2666860470342661 / 2500000000000000) : ℚ) : ℝ)

theorem drv4976_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4976 (Function.update z (0 : Fin 8) t))
      (n5307 z) (z 0) :=
  update_mul_at z 0 n4975 n95 (n147 z) (n304 z)
    (drv4975_0 z hz) (drv95_0 z hz)

theorem drv4976_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4976 (Function.update z (1 : Fin 8) t))
      (n5331 z) (z 1) :=
  update_mul_at z 1 n4975 n95 (n147 z) (n511 z)
    (drv4975_1 z hz) (drv95_1 z hz)

theorem drv4976_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4976 (Function.update z (2 : Fin 8) t))
      (n5355 z) (z 2) :=
  update_mul_at z 2 n4975 n95 (n147 z) (n647 z)
    (drv4975_2 z hz) (drv95_2 z hz)

theorem drv4976_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4976 (Function.update z (3 : Fin 8) t))
      (n5379 z) (z 3) :=
  update_mul_at z 3 n4975 n95 (n147 z) (n753 z)
    (drv4975_3 z hz) (drv95_3 z hz)

theorem drv4976_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4976 (Function.update z (4 : Fin 8) t))
      (n5400 z) (z 4) :=
  update_mul_at z 4 n4975 n95 (n147 z) (n839 z)
    (drv4975_4 z hz) (drv95_4 z hz)

theorem drv4976_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4976 (Function.update z (5 : Fin 8) t))
      (n5331 z) (z 5) :=
  update_mul_at z 5 n4975 n95 (n147 z) (n511 z)
    (drv4975_5 z hz) (drv95_5 z hz)

theorem drv4976_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4976 (Function.update z (6 : Fin 8) t))
      (n5331 z) (z 6) :=
  update_mul_at z 6 n4975 n95 (n147 z) (n511 z)
    (drv4975_6 z hz) (drv95_6 z hz)

theorem drv4976_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4976 (Function.update z (7 : Fin 8) t))
      (n5331 z) (z 7) :=
  update_mul_at z 7 n4975 n95 (n147 z) (n511 z)
    (drv4975_7 z hz) (drv95_7 z hz)

theorem drv4977_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4977 (Function.update z (0 : Fin 8) t))
      (n5308 z) (z 0) :=
  (drv4974_0 z hz).add (drv4976_0 z hz)

theorem drv4977_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4977 (Function.update z (1 : Fin 8) t))
      (n5332 z) (z 1) :=
  (drv4974_1 z hz).add (drv4976_1 z hz)

theorem drv4977_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4977 (Function.update z (2 : Fin 8) t))
      (n5356 z) (z 2) :=
  (drv4974_2 z hz).add (drv4976_2 z hz)

theorem drv4977_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4977 (Function.update z (3 : Fin 8) t))
      (n5380 z) (z 3) :=
  (drv4974_3 z hz).add (drv4976_3 z hz)

theorem drv4977_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4977 (Function.update z (4 : Fin 8) t))
      (n5401 z) (z 4) :=
  (drv4974_4 z hz).add (drv4976_4 z hz)

theorem drv4977_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4977 (Function.update z (5 : Fin 8) t))
      (n5420 z) (z 5) :=
  (drv4974_5 z hz).add (drv4976_5 z hz)

theorem drv4977_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4977 (Function.update z (6 : Fin 8) t))
      (n5420 z) (z 6) :=
  (drv4974_6 z hz).add (drv4976_6 z hz)

theorem drv4977_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4977 (Function.update z (7 : Fin 8) t))
      (n5420 z) (z 7) :=
  (drv4974_7 z hz).add (drv4976_7 z hz)

theorem drv4978_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4978 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n4978, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((8330591109353787 / 10000000000000000) : ℚ) : ℝ)

theorem drv4978_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4978 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n4978, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((8330591109353787 / 10000000000000000) : ℚ) : ℝ)

theorem drv4978_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4978 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n4978, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((8330591109353787 / 10000000000000000) : ℚ) : ℝ)

theorem drv4978_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4978 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n4978, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((8330591109353787 / 10000000000000000) : ℚ) : ℝ)

theorem drv4978_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4978 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n4978, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((8330591109353787 / 10000000000000000) : ℚ) : ℝ)

theorem drv4978_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4978 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n4978, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((8330591109353787 / 10000000000000000) : ℚ) : ℝ)

theorem drv4978_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4978 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n4978, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((8330591109353787 / 10000000000000000) : ℚ) : ℝ)

theorem drv4978_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4978 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n4978, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((8330591109353787 / 10000000000000000) : ℚ) : ℝ)

theorem drv4979_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4979 (Function.update z (0 : Fin 8) t))
      (n5310 z) (z 0) :=
  update_mul_at z 0 n4978 n146 (n147 z) (n418 z)
    (drv4978_0 z hz) (drv146_0 z hz)

theorem drv4979_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4979 (Function.update z (1 : Fin 8) t))
      (n5334 z) (z 1) :=
  update_mul_at z 1 n4978 n146 (n147 z) (n572 z)
    (drv4978_1 z hz) (drv146_1 z hz)

theorem drv4979_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4979 (Function.update z (2 : Fin 8) t))
      (n5358 z) (z 2) :=
  update_mul_at z 2 n4978 n146 (n147 z) (n708 z)
    (drv4978_2 z hz) (drv146_2 z hz)

theorem drv4979_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4979 (Function.update z (3 : Fin 8) t))
      (n5382 z) (z 3) :=
  update_mul_at z 3 n4978 n146 (n147 z) (n826 z)
    (drv4978_3 z hz) (drv146_3 z hz)

theorem drv4979_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4979 (Function.update z (4 : Fin 8) t))
      (n5403 z) (z 4) :=
  update_mul_at z 4 n4978 n146 (n147 z) (n900 z)
    (drv4978_4 z hz) (drv146_4 z hz)

theorem drv4979_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4979 (Function.update z (5 : Fin 8) t))
      (n5422 z) (z 5) :=
  update_mul_at z 5 n4978 n146 (n147 z) (n917 z)
    (drv4978_5 z hz) (drv146_5 z hz)

theorem drv4979_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4979 (Function.update z (6 : Fin 8) t))
      (n5422 z) (z 6) :=
  update_mul_at z 6 n4978 n146 (n147 z) (n917 z)
    (drv4978_6 z hz) (drv146_6 z hz)

theorem drv4979_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4979 (Function.update z (7 : Fin 8) t))
      (n5422 z) (z 7) :=
  update_mul_at z 7 n4978 n146 (n147 z) (n917 z)
    (drv4978_7 z hz) (drv146_7 z hz)

theorem drv4980_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4980 (Function.update z (0 : Fin 8) t))
      (n5311 z) (z 0) :=
  (drv4977_0 z hz).add (drv4979_0 z hz)

theorem drv4980_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4980 (Function.update z (1 : Fin 8) t))
      (n5335 z) (z 1) :=
  (drv4977_1 z hz).add (drv4979_1 z hz)

theorem drv4980_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4980 (Function.update z (2 : Fin 8) t))
      (n5359 z) (z 2) :=
  (drv4977_2 z hz).add (drv4979_2 z hz)

theorem drv4980_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4980 (Function.update z (3 : Fin 8) t))
      (n5383 z) (z 3) :=
  (drv4977_3 z hz).add (drv4979_3 z hz)

theorem drv4980_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4980 (Function.update z (4 : Fin 8) t))
      (n5404 z) (z 4) :=
  (drv4977_4 z hz).add (drv4979_4 z hz)

theorem drv4980_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4980 (Function.update z (5 : Fin 8) t))
      (n5423 z) (z 5) :=
  (drv4977_5 z hz).add (drv4979_5 z hz)

theorem drv4980_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4980 (Function.update z (6 : Fin 8) t))
      (n5423 z) (z 6) :=
  (drv4977_6 z hz).add (drv4979_6 z hz)

theorem drv4980_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4980 (Function.update z (7 : Fin 8) t))
      (n5423 z) (z 7) :=
  (drv4977_7 z hz).add (drv4979_7 z hz)

theorem drv4981_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4981 (Function.update z (0 : Fin 8) t))
      (n5313 z) (z 0) :=
  update_mul_at z 0 n4959 n421 (n147 z) (n1369 z)
    (drv4959_0 z hz) (drv421_0 z hz)

theorem drv4981_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4981 (Function.update z (1 : Fin 8) t))
      (n5337 z) (z 1) :=
  update_mul_at z 1 n4959 n421 (n147 z) (n1650 z)
    (drv4959_1 z hz) (drv421_1 z hz)

theorem drv4981_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4981 (Function.update z (2 : Fin 8) t))
      (n5361 z) (z 2) :=
  update_mul_at z 2 n4959 n421 (n147 z) (n1907 z)
    (drv4959_2 z hz) (drv421_2 z hz)

theorem drv4981_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4981 (Function.update z (3 : Fin 8) t))
      (n5385 z) (z 3) :=
  update_mul_at z 3 n4959 n421 (n147 z) (n2134 z)
    (drv4959_3 z hz) (drv421_3 z hz)

theorem drv4981_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4981 (Function.update z (4 : Fin 8) t))
      (n5406 z) (z 4) :=
  update_mul_at z 4 n4959 n421 (n147 z) (n2275 z)
    (drv4959_4 z hz) (drv421_4 z hz)

theorem drv4981_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4981 (Function.update z (5 : Fin 8) t))
      (n5425 z) (z 5) :=
  update_mul_at z 5 n4959 n421 (n147 z) (n2312 z)
    (drv4959_5 z hz) (drv421_5 z hz)

theorem drv4981_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4981 (Function.update z (6 : Fin 8) t))
      (n5440 z) (z 6) :=
  update_mul_at z 6 n4959 n421 (n147 z) (n2317 z)
    (drv4959_6 z hz) (drv421_6 z hz)

theorem drv4981_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4981 (Function.update z (7 : Fin 8) t))
      (n5455 z) (z 7) :=
  update_mul_at z 7 n4959 n421 (n147 z) (n2322 z)
    (drv4959_7 z hz) (drv421_7 z hz)

theorem drv4982_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4982 (Function.update z (0 : Fin 8) t))
      (n5314 z) (z 0) :=
  (drv4980_0 z hz).add (drv4981_0 z hz)

theorem drv4982_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4982 (Function.update z (1 : Fin 8) t))
      (n5338 z) (z 1) :=
  (drv4980_1 z hz).add (drv4981_1 z hz)

theorem drv4982_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4982 (Function.update z (2 : Fin 8) t))
      (n5362 z) (z 2) :=
  (drv4980_2 z hz).add (drv4981_2 z hz)

theorem drv4982_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4982 (Function.update z (3 : Fin 8) t))
      (n5386 z) (z 3) :=
  (drv4980_3 z hz).add (drv4981_3 z hz)

theorem drv4982_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4982 (Function.update z (4 : Fin 8) t))
      (n5407 z) (z 4) :=
  (drv4980_4 z hz).add (drv4981_4 z hz)

theorem drv4982_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4982 (Function.update z (5 : Fin 8) t))
      (n5426 z) (z 5) :=
  (drv4980_5 z hz).add (drv4981_5 z hz)

theorem drv4982_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4982 (Function.update z (6 : Fin 8) t))
      (n5441 z) (z 6) :=
  (drv4980_6 z hz).add (drv4981_6 z hz)

theorem drv4982_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4982 (Function.update z (7 : Fin 8) t))
      (n5456 z) (z 7) :=
  (drv4980_7 z hz).add (drv4981_7 z hz)

theorem drv4983_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4983 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n4983, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-3833383143143757 / 5000000000000000) : ℚ) : ℝ)

theorem drv4983_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4983 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n4983, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-3833383143143757 / 5000000000000000) : ℚ) : ℝ)

theorem drv4983_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4983 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n4983, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-3833383143143757 / 5000000000000000) : ℚ) : ℝ)

theorem drv4983_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4983 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n4983, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-3833383143143757 / 5000000000000000) : ℚ) : ℝ)

theorem drv4983_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4983 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n4983, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-3833383143143757 / 5000000000000000) : ℚ) : ℝ)

theorem drv4983_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4983 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n4983, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-3833383143143757 / 5000000000000000) : ℚ) : ℝ)

theorem drv4983_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4983 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n4983, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-3833383143143757 / 5000000000000000) : ℚ) : ℝ)

theorem drv4983_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4983 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n4983, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-3833383143143757 / 5000000000000000) : ℚ) : ℝ)

theorem drv4984_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4984 (Function.update z (0 : Fin 8) t))
      (n5316 z) (z 0) :=
  update_mul_at z 0 n4983 n575 (n147 z) (n2535 z)
    (drv4983_0 z hz) (drv575_0 z hz)

theorem drv4984_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4984 (Function.update z (1 : Fin 8) t))
      (n5340 z) (z 1) :=
  update_mul_at z 1 n4983 n575 (n147 z) (n2756 z)
    (drv4983_1 z hz) (drv575_1 z hz)

theorem drv4984_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4984 (Function.update z (2 : Fin 8) t))
      (n5364 z) (z 2) :=
  update_mul_at z 2 n4983 n575 (n147 z) (n2921 z)
    (drv4983_2 z hz) (drv575_2 z hz)

theorem drv4984_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4984 (Function.update z (3 : Fin 8) t))
      (n5388 z) (z 3) :=
  update_mul_at z 3 n4983 n575 (n147 z) (n3022 z)
    (drv4983_3 z hz) (drv575_3 z hz)

theorem drv4984_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4984 (Function.update z (4 : Fin 8) t))
      (n5409 z) (z 4) :=
  update_mul_at z 4 n4983 n575 (n147 z) (n3081 z)
    (drv4983_4 z hz) (drv575_4 z hz)

theorem drv4984_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4984 (Function.update z (5 : Fin 8) t))
      (n5428 z) (z 5) :=
  update_mul_at z 5 n4983 n575 (n147 z) (n3111 z)
    (drv4983_5 z hz) (drv575_5 z hz)

theorem drv4984_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4984 (Function.update z (6 : Fin 8) t))
      (n5443 z) (z 6) :=
  update_mul_at z 6 n4983 n575 (n147 z) (n3116 z)
    (drv4983_6 z hz) (drv575_6 z hz)

theorem drv4984_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4984 (Function.update z (7 : Fin 8) t))
      (n5458 z) (z 7) :=
  update_mul_at z 7 n4983 n575 (n147 z) (n3121 z)
    (drv4983_7 z hz) (drv575_7 z hz)

theorem drv4985_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4985 (Function.update z (0 : Fin 8) t))
      (n5317 z) (z 0) :=
  (drv4982_0 z hz).add (drv4984_0 z hz)

theorem drv4985_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4985 (Function.update z (1 : Fin 8) t))
      (n5341 z) (z 1) :=
  (drv4982_1 z hz).add (drv4984_1 z hz)

theorem drv4985_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4985 (Function.update z (2 : Fin 8) t))
      (n5365 z) (z 2) :=
  (drv4982_2 z hz).add (drv4984_2 z hz)

theorem drv4985_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4985 (Function.update z (3 : Fin 8) t))
      (n5389 z) (z 3) :=
  (drv4982_3 z hz).add (drv4984_3 z hz)

theorem drv4985_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4985 (Function.update z (4 : Fin 8) t))
      (n5410 z) (z 4) :=
  (drv4982_4 z hz).add (drv4984_4 z hz)

theorem drv4985_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4985 (Function.update z (5 : Fin 8) t))
      (n5429 z) (z 5) :=
  (drv4982_5 z hz).add (drv4984_5 z hz)

theorem drv4985_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4985 (Function.update z (6 : Fin 8) t))
      (n5444 z) (z 6) :=
  (drv4982_6 z hz).add (drv4984_6 z hz)

theorem drv4985_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4985 (Function.update z (7 : Fin 8) t))
      (n5459 z) (z 7) :=
  (drv4982_7 z hz).add (drv4984_7 z hz)

theorem drv4986_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4986 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n4986, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-3836110203974793 / 5000000000000000) : ℚ) : ℝ)

theorem drv4986_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4986 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n4986, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-3836110203974793 / 5000000000000000) : ℚ) : ℝ)

theorem drv4986_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4986 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n4986, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-3836110203974793 / 5000000000000000) : ℚ) : ℝ)

theorem drv4986_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4986 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n4986, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-3836110203974793 / 5000000000000000) : ℚ) : ℝ)

theorem drv4986_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4986 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n4986, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-3836110203974793 / 5000000000000000) : ℚ) : ℝ)

theorem drv4986_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4986 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n4986, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-3836110203974793 / 5000000000000000) : ℚ) : ℝ)

theorem drv4986_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4986 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n4986, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-3836110203974793 / 5000000000000000) : ℚ) : ℝ)

theorem drv4986_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4986 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n4986, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-3836110203974793 / 5000000000000000) : ℚ) : ℝ)

theorem drv4987_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4987 (Function.update z (0 : Fin 8) t))
      (n5319 z) (z 0) :=
  update_mul_at z 0 n4986 n711 (n147 z) (n3314 z)
    (drv4986_0 z hz) (drv711_0 z hz)

theorem drv4987_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4987 (Function.update z (1 : Fin 8) t))
      (n5343 z) (z 1) :=
  update_mul_at z 1 n4986 n711 (n147 z) (n3465 z)
    (drv4986_1 z hz) (drv711_1 z hz)

theorem drv4987_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4987 (Function.update z (2 : Fin 8) t))
      (n5367 z) (z 2) :=
  update_mul_at z 2 n4986 n711 (n147 z) (n3668 z)
    (drv4986_2 z hz) (drv711_2 z hz)

theorem drv4987_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4987 (Function.update z (3 : Fin 8) t))
      (n5391 z) (z 3) :=
  update_mul_at z 3 n4986 n711 (n147 z) (n3774 z)
    (drv4986_3 z hz) (drv711_3 z hz)

theorem drv4987_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4987 (Function.update z (4 : Fin 8) t))
      (n5412 z) (z 4) :=
  update_mul_at z 4 n4986 n711 (n147 z) (n3833 z)
    (drv4986_4 z hz) (drv711_4 z hz)

theorem drv4987_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4987 (Function.update z (5 : Fin 8) t))
      (n5431 z) (z 5) :=
  update_mul_at z 5 n4986 n711 (n147 z) (n3863 z)
    (drv4986_5 z hz) (drv711_5 z hz)

theorem drv4987_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4987 (Function.update z (6 : Fin 8) t))
      (n5446 z) (z 6) :=
  update_mul_at z 6 n4986 n711 (n147 z) (n3868 z)
    (drv4986_6 z hz) (drv711_6 z hz)

theorem drv4987_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4987 (Function.update z (7 : Fin 8) t))
      (n5461 z) (z 7) :=
  update_mul_at z 7 n4986 n711 (n147 z) (n3873 z)
    (drv4986_7 z hz) (drv711_7 z hz)

theorem drv4988_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4988 (Function.update z (0 : Fin 8) t))
      (n5320 z) (z 0) :=
  (drv4985_0 z hz).add (drv4987_0 z hz)

theorem drv4988_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4988 (Function.update z (1 : Fin 8) t))
      (n5344 z) (z 1) :=
  (drv4985_1 z hz).add (drv4987_1 z hz)

theorem drv4988_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4988 (Function.update z (2 : Fin 8) t))
      (n5368 z) (z 2) :=
  (drv4985_2 z hz).add (drv4987_2 z hz)

theorem drv4988_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4988 (Function.update z (3 : Fin 8) t))
      (n5392 z) (z 3) :=
  (drv4985_3 z hz).add (drv4987_3 z hz)

theorem drv4988_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4988 (Function.update z (4 : Fin 8) t))
      (n5413 z) (z 4) :=
  (drv4985_4 z hz).add (drv4987_4 z hz)

theorem drv4988_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4988 (Function.update z (5 : Fin 8) t))
      (n5432 z) (z 5) :=
  (drv4985_5 z hz).add (drv4987_5 z hz)

theorem drv4988_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4988 (Function.update z (6 : Fin 8) t))
      (n5447 z) (z 6) :=
  (drv4985_6 z hz).add (drv4987_6 z hz)

theorem drv4988_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4988 (Function.update z (7 : Fin 8) t))
      (n5462 z) (z 7) :=
  (drv4985_7 z hz).add (drv4987_7 z hz)

theorem drv4989_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4989 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n4989, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-8805529201968137 / 5000000000000000) : ℚ) : ℝ)

theorem drv4989_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4989 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n4989, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-8805529201968137 / 5000000000000000) : ℚ) : ℝ)

theorem drv4989_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4989 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n4989, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-8805529201968137 / 5000000000000000) : ℚ) : ℝ)

theorem drv4989_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4989 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n4989, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-8805529201968137 / 5000000000000000) : ℚ) : ℝ)

theorem drv4989_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4989 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n4989, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-8805529201968137 / 5000000000000000) : ℚ) : ℝ)

theorem drv4989_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4989 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n4989, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-8805529201968137 / 5000000000000000) : ℚ) : ℝ)

theorem drv4989_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4989 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n4989, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-8805529201968137 / 5000000000000000) : ℚ) : ℝ)

theorem drv4989_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4989 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n4989, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-8805529201968137 / 5000000000000000) : ℚ) : ℝ)

theorem drv4990_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4990 (Function.update z (0 : Fin 8) t))
      (n5322 z) (z 0) :=
  update_mul_at z 0 n4989 n829 (n147 z) (n4040 z)
    (drv4989_0 z hz) (drv829_0 z hz)

theorem drv4990_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4990 (Function.update z (1 : Fin 8) t))
      (n5346 z) (z 1) :=
  update_mul_at z 1 n4989 n829 (n147 z) (n4130 z)
    (drv4989_1 z hz) (drv829_1 z hz)

theorem drv4990_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4990 (Function.update z (2 : Fin 8) t))
      (n5370 z) (z 2) :=
  update_mul_at z 2 n4989 n829 (n147 z) (n4222 z)
    (drv4989_2 z hz) (drv829_2 z hz)

theorem drv4990_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4990 (Function.update z (3 : Fin 8) t))
      (n5394 z) (z 3) :=
  update_mul_at z 3 n4989 n829 (n147 z) (n4396 z)
    (drv4989_3 z hz) (drv829_3 z hz)

theorem drv4990_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4990 (Function.update z (4 : Fin 8) t))
      (n5415 z) (z 4) :=
  update_mul_at z 4 n4989 n829 (n147 z) (n4485 z)
    (drv4989_4 z hz) (drv829_4 z hz)

theorem drv4990_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4990 (Function.update z (5 : Fin 8) t))
      (n5434 z) (z 5) :=
  update_mul_at z 5 n4989 n829 (n147 z) (n4518 z)
    (drv4989_5 z hz) (drv829_5 z hz)

theorem drv4990_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4990 (Function.update z (6 : Fin 8) t))
      (n5449 z) (z 6) :=
  update_mul_at z 6 n4989 n829 (n147 z) (n4523 z)
    (drv4989_6 z hz) (drv829_6 z hz)

theorem drv4990_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4990 (Function.update z (7 : Fin 8) t))
      (n5464 z) (z 7) :=
  update_mul_at z 7 n4989 n829 (n147 z) (n4528 z)
    (drv4989_7 z hz) (drv829_7 z hz)

theorem drv4991_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4991 (Function.update z (0 : Fin 8) t))
      (n5323 z) (z 0) :=
  (drv4988_0 z hz).add (drv4990_0 z hz)

theorem drv4991_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4991 (Function.update z (1 : Fin 8) t))
      (n5347 z) (z 1) :=
  (drv4988_1 z hz).add (drv4990_1 z hz)

theorem drv4991_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4991 (Function.update z (2 : Fin 8) t))
      (n5371 z) (z 2) :=
  (drv4988_2 z hz).add (drv4990_2 z hz)

theorem drv4991_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4991 (Function.update z (3 : Fin 8) t))
      (n5395 z) (z 3) :=
  (drv4988_3 z hz).add (drv4990_3 z hz)

theorem drv4991_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4991 (Function.update z (4 : Fin 8) t))
      (n5416 z) (z 4) :=
  (drv4988_4 z hz).add (drv4990_4 z hz)

theorem drv4991_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4991 (Function.update z (5 : Fin 8) t))
      (n5435 z) (z 5) :=
  (drv4988_5 z hz).add (drv4990_5 z hz)

theorem drv4991_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4991 (Function.update z (6 : Fin 8) t))
      (n5450 z) (z 6) :=
  (drv4988_6 z hz).add (drv4990_6 z hz)

theorem drv4991_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4991 (Function.update z (7 : Fin 8) t))
      (n5465 z) (z 7) :=
  (drv4988_7 z hz).add (drv4990_7 z hz)

theorem drv4992_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4992 (Function.update z (0 : Fin 8) t))
      (n5324 z) (z 0) :=
  (drv4991_0 z hz).add (drv4968_0 z hz)

theorem drv4992_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4992 (Function.update z (1 : Fin 8) t))
      (n5348 z) (z 1) :=
  (drv4991_1 z hz).add (drv4968_1 z hz)

theorem drv4992_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4992 (Function.update z (2 : Fin 8) t))
      (n5372 z) (z 2) :=
  (drv4991_2 z hz).add (drv4968_2 z hz)

theorem drv4992_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4992 (Function.update z (3 : Fin 8) t))
      (n5396 z) (z 3) :=
  (drv4991_3 z hz).add (drv4968_3 z hz)

theorem drv4992_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4992 (Function.update z (4 : Fin 8) t))
      (n5417 z) (z 4) :=
  (drv4991_4 z hz).add (drv4968_4 z hz)

theorem drv4992_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4992 (Function.update z (5 : Fin 8) t))
      (n5436 z) (z 5) :=
  (drv4991_5 z hz).add (drv4968_5 z hz)

theorem drv4992_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4992 (Function.update z (6 : Fin 8) t))
      (n5451 z) (z 6) :=
  (drv4991_6 z hz).add (drv4968_6 z hz)

theorem drv4992_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4992 (Function.update z (7 : Fin 8) t))
      (n5466 z) (z 7) :=
  (drv4991_7 z hz).add (drv4968_7 z hz)

theorem drv4993_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4993 (Function.update z (0 : Fin 8) t))
      (n5325 z) (z 0) :=
  (drv4992_0 z hz).neg

theorem drv4993_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4993 (Function.update z (1 : Fin 8) t))
      (n5349 z) (z 1) :=
  (drv4992_1 z hz).neg

theorem drv4993_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4993 (Function.update z (2 : Fin 8) t))
      (n5373 z) (z 2) :=
  (drv4992_2 z hz).neg

theorem drv4993_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4993 (Function.update z (3 : Fin 8) t))
      (n5397 z) (z 3) :=
  (drv4992_3 z hz).neg

theorem drv4993_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4993 (Function.update z (4 : Fin 8) t))
      (n5418 z) (z 4) :=
  (drv4992_4 z hz).neg

theorem drv4993_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4993 (Function.update z (5 : Fin 8) t))
      (n5437 z) (z 5) :=
  (drv4992_5 z hz).neg

theorem drv4993_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4993 (Function.update z (6 : Fin 8) t))
      (n5452 z) (z 6) :=
  (drv4992_6 z hz).neg

theorem drv4993_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4993 (Function.update z (7 : Fin 8) t))
      (n5467 z) (z 7) :=
  (drv4992_7 z hz).neg

theorem drv4994_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4994 (Function.update z (0 : Fin 8) t))
      (n5326 z) (z 0) :=
  (drv1_0 z hz).add (drv4993_0 z hz)

theorem drv4994_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4994 (Function.update z (1 : Fin 8) t))
      (n5350 z) (z 1) :=
  (drv1_1 z hz).add (drv4993_1 z hz)

theorem drv4994_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4994 (Function.update z (2 : Fin 8) t))
      (n5374 z) (z 2) :=
  (drv1_2 z hz).add (drv4993_2 z hz)

theorem drv4994_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4994 (Function.update z (3 : Fin 8) t))
      (n5398 z) (z 3) :=
  (drv1_3 z hz).add (drv4993_3 z hz)

theorem drv4994_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4994 (Function.update z (4 : Fin 8) t))
      (n5419 z) (z 4) :=
  (drv1_4 z hz).add (drv4993_4 z hz)

theorem drv4994_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4994 (Function.update z (5 : Fin 8) t))
      (n5438 z) (z 5) :=
  (drv1_5 z hz).add (drv4993_5 z hz)

theorem drv4994_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4994 (Function.update z (6 : Fin 8) t))
      (n5453 z) (z 6) :=
  (drv1_6 z hz).add (drv4993_6 z hz)

theorem drv4994_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4994 (Function.update z (7 : Fin 8) t))
      (n5468 z) (z 7) :=
  (drv1_7 z hz).add (drv4993_7 z hz)

theorem drv4995_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4995 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n4995, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((1134916915619799 / 5000000000000000) : ℚ) : ℝ)

theorem drv4995_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4995 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n4995, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((1134916915619799 / 5000000000000000) : ℚ) : ℝ)

theorem drv4995_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4995 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n4995, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((1134916915619799 / 5000000000000000) : ℚ) : ℝ)

theorem drv4995_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4995 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n4995, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((1134916915619799 / 5000000000000000) : ℚ) : ℝ)

theorem drv4995_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4995 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n4995, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((1134916915619799 / 5000000000000000) : ℚ) : ℝ)

theorem drv4995_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4995 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n4995, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((1134916915619799 / 5000000000000000) : ℚ) : ℝ)

theorem drv4995_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4995 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n4995, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((1134916915619799 / 5000000000000000) : ℚ) : ℝ)

theorem drv4995_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4995 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n4995, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((1134916915619799 / 5000000000000000) : ℚ) : ℝ)

theorem drv4996_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4996 (Function.update z (0 : Fin 8) t))
      (n5470 z) (z 0) :=
  update_mul_at z 0 n4995 n77 (n147 z) (n244 z)
    (drv4995_0 z hz) (drv77_0 z hz)

theorem drv4996_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4996 (Function.update z (1 : Fin 8) t))
      (n5494 z) (z 1) :=
  update_mul_at z 1 n4995 n77 (n147 z) (n489 z)
    (drv4995_1 z hz) (drv77_1 z hz)

theorem drv4996_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4996 (Function.update z (2 : Fin 8) t))
      (n5518 z) (z 2) :=
  update_mul_at z 2 n4995 n77 (n147 z) (n618 z)
    (drv4995_2 z hz) (drv77_2 z hz)

theorem drv4996_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4996 (Function.update z (3 : Fin 8) t))
      (n5542 z) (z 3) :=
  update_mul_at z 3 n4995 n77 (n147 z) (n716 z)
    (drv4995_3 z hz) (drv77_3 z hz)

theorem drv4996_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4996 (Function.update z (4 : Fin 8) t))
      (n5542 z) (z 4) :=
  update_mul_at z 4 n4995 n77 (n147 z) (n716 z)
    (drv4995_4 z hz) (drv77_4 z hz)

theorem drv4996_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4996 (Function.update z (5 : Fin 8) t))
      (n5542 z) (z 5) :=
  update_mul_at z 5 n4995 n77 (n147 z) (n716 z)
    (drv4995_5 z hz) (drv77_5 z hz)

theorem drv4996_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4996 (Function.update z (6 : Fin 8) t))
      (n5542 z) (z 6) :=
  update_mul_at z 6 n4995 n77 (n147 z) (n716 z)
    (drv4995_6 z hz) (drv77_6 z hz)

theorem drv4996_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4996 (Function.update z (7 : Fin 8) t))
      (n5542 z) (z 7) :=
  update_mul_at z 7 n4995 n77 (n147 z) (n716 z)
    (drv4995_7 z hz) (drv77_7 z hz)

theorem drv4997_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4997 (Function.update z (0 : Fin 8) t))
      (n5471 z) (z 0) :=
  (drv147_0 z hz).add (drv4996_0 z hz)

theorem drv4997_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4997 (Function.update z (1 : Fin 8) t))
      (n5495 z) (z 1) :=
  (drv147_1 z hz).add (drv4996_1 z hz)

theorem drv4997_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4997 (Function.update z (2 : Fin 8) t))
      (n5519 z) (z 2) :=
  (drv147_2 z hz).add (drv4996_2 z hz)

theorem drv4997_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4997 (Function.update z (3 : Fin 8) t))
      (n5543 z) (z 3) :=
  (drv147_3 z hz).add (drv4996_3 z hz)

theorem drv4997_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4997 (Function.update z (4 : Fin 8) t))
      (n5543 z) (z 4) :=
  (drv147_4 z hz).add (drv4996_4 z hz)

theorem drv4997_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4997 (Function.update z (5 : Fin 8) t))
      (n5543 z) (z 5) :=
  (drv147_5 z hz).add (drv4996_5 z hz)

theorem drv4997_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4997 (Function.update z (6 : Fin 8) t))
      (n5543 z) (z 6) :=
  (drv147_6 z hz).add (drv4996_6 z hz)

theorem drv4997_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4997 (Function.update z (7 : Fin 8) t))
      (n5543 z) (z 7) :=
  (drv147_7 z hz).add (drv4996_7 z hz)

theorem drv4998_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4998 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n4998, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-386047172500831 / 400000000000000) : ℚ) : ℝ)

theorem drv4998_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4998 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n4998, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-386047172500831 / 400000000000000) : ℚ) : ℝ)

theorem drv4998_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4998 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n4998, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-386047172500831 / 400000000000000) : ℚ) : ℝ)

theorem drv4998_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4998 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n4998, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-386047172500831 / 400000000000000) : ℚ) : ℝ)

theorem drv4998_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4998 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n4998, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-386047172500831 / 400000000000000) : ℚ) : ℝ)

theorem drv4998_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4998 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n4998, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-386047172500831 / 400000000000000) : ℚ) : ℝ)

theorem drv4998_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4998 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n4998, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-386047172500831 / 400000000000000) : ℚ) : ℝ)

theorem drv4998_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n4998 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n4998, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-386047172500831 / 400000000000000) : ℚ) : ℝ)

theorem drv4999_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4999 (Function.update z (0 : Fin 8) t))
      (n5473 z) (z 0) :=
  update_mul_at z 0 n4998 n95 (n147 z) (n304 z)
    (drv4998_0 z hz) (drv95_0 z hz)

theorem drv4999_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4999 (Function.update z (1 : Fin 8) t))
      (n5497 z) (z 1) :=
  update_mul_at z 1 n4998 n95 (n147 z) (n511 z)
    (drv4998_1 z hz) (drv95_1 z hz)

theorem drv4999_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4999 (Function.update z (2 : Fin 8) t))
      (n5521 z) (z 2) :=
  update_mul_at z 2 n4998 n95 (n147 z) (n647 z)
    (drv4998_2 z hz) (drv95_2 z hz)

theorem drv4999_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4999 (Function.update z (3 : Fin 8) t))
      (n5545 z) (z 3) :=
  update_mul_at z 3 n4998 n95 (n147 z) (n753 z)
    (drv4998_3 z hz) (drv95_3 z hz)

theorem drv4999_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4999 (Function.update z (4 : Fin 8) t))
      (n5566 z) (z 4) :=
  update_mul_at z 4 n4998 n95 (n147 z) (n839 z)
    (drv4998_4 z hz) (drv95_4 z hz)

theorem drv4999_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4999 (Function.update z (5 : Fin 8) t))
      (n5497 z) (z 5) :=
  update_mul_at z 5 n4998 n95 (n147 z) (n511 z)
    (drv4998_5 z hz) (drv95_5 z hz)

theorem drv4999_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4999 (Function.update z (6 : Fin 8) t))
      (n5497 z) (z 6) :=
  update_mul_at z 6 n4998 n95 (n147 z) (n511 z)
    (drv4998_6 z hz) (drv95_6 z hz)

theorem drv4999_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n4999 (Function.update z (7 : Fin 8) t))
      (n5497 z) (z 7) :=
  update_mul_at z 7 n4998 n95 (n147 z) (n511 z)
    (drv4998_7 z hz) (drv95_7 z hz)

theorem drv5000_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5000 (Function.update z (0 : Fin 8) t))
      (n5474 z) (z 0) :=
  (drv4997_0 z hz).add (drv4999_0 z hz)

theorem drv5000_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5000 (Function.update z (1 : Fin 8) t))
      (n5498 z) (z 1) :=
  (drv4997_1 z hz).add (drv4999_1 z hz)

theorem drv5000_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5000 (Function.update z (2 : Fin 8) t))
      (n5522 z) (z 2) :=
  (drv4997_2 z hz).add (drv4999_2 z hz)

theorem drv5000_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5000 (Function.update z (3 : Fin 8) t))
      (n5546 z) (z 3) :=
  (drv4997_3 z hz).add (drv4999_3 z hz)

theorem drv5000_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5000 (Function.update z (4 : Fin 8) t))
      (n5567 z) (z 4) :=
  (drv4997_4 z hz).add (drv4999_4 z hz)

theorem drv5000_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5000 (Function.update z (5 : Fin 8) t))
      (n5586 z) (z 5) :=
  (drv4997_5 z hz).add (drv4999_5 z hz)

theorem drv5000_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5000 (Function.update z (6 : Fin 8) t))
      (n5586 z) (z 6) :=
  (drv4997_6 z hz).add (drv4999_6 z hz)

theorem drv5000_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5000 (Function.update z (7 : Fin 8) t))
      (n5586 z) (z 7) :=
  (drv4997_7 z hz).add (drv4999_7 z hz)

theorem drv5001_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5001 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5001, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((1465267021649983 / 2000000000000000) : ℚ) : ℝ)

theorem drv5001_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5001 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5001, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((1465267021649983 / 2000000000000000) : ℚ) : ℝ)

theorem drv5001_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5001 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5001, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((1465267021649983 / 2000000000000000) : ℚ) : ℝ)

theorem drv5001_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5001 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5001, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((1465267021649983 / 2000000000000000) : ℚ) : ℝ)

theorem drv5001_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5001 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5001, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((1465267021649983 / 2000000000000000) : ℚ) : ℝ)

theorem drv5001_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5001 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5001, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((1465267021649983 / 2000000000000000) : ℚ) : ℝ)

theorem drv5001_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5001 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5001, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((1465267021649983 / 2000000000000000) : ℚ) : ℝ)

theorem drv5001_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5001 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5001, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((1465267021649983 / 2000000000000000) : ℚ) : ℝ)

theorem drv5002_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5002 (Function.update z (0 : Fin 8) t))
      (n5476 z) (z 0) :=
  update_mul_at z 0 n5001 n146 (n147 z) (n418 z)
    (drv5001_0 z hz) (drv146_0 z hz)

theorem drv5002_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5002 (Function.update z (1 : Fin 8) t))
      (n5500 z) (z 1) :=
  update_mul_at z 1 n5001 n146 (n147 z) (n572 z)
    (drv5001_1 z hz) (drv146_1 z hz)

theorem drv5002_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5002 (Function.update z (2 : Fin 8) t))
      (n5524 z) (z 2) :=
  update_mul_at z 2 n5001 n146 (n147 z) (n708 z)
    (drv5001_2 z hz) (drv146_2 z hz)

theorem drv5002_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5002 (Function.update z (3 : Fin 8) t))
      (n5548 z) (z 3) :=
  update_mul_at z 3 n5001 n146 (n147 z) (n826 z)
    (drv5001_3 z hz) (drv146_3 z hz)

theorem drv5002_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5002 (Function.update z (4 : Fin 8) t))
      (n5569 z) (z 4) :=
  update_mul_at z 4 n5001 n146 (n147 z) (n900 z)
    (drv5001_4 z hz) (drv146_4 z hz)

theorem drv5002_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5002 (Function.update z (5 : Fin 8) t))
      (n5588 z) (z 5) :=
  update_mul_at z 5 n5001 n146 (n147 z) (n917 z)
    (drv5001_5 z hz) (drv146_5 z hz)

theorem drv5002_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5002 (Function.update z (6 : Fin 8) t))
      (n5588 z) (z 6) :=
  update_mul_at z 6 n5001 n146 (n147 z) (n917 z)
    (drv5001_6 z hz) (drv146_6 z hz)

theorem drv5002_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5002 (Function.update z (7 : Fin 8) t))
      (n5588 z) (z 7) :=
  update_mul_at z 7 n5001 n146 (n147 z) (n917 z)
    (drv5001_7 z hz) (drv146_7 z hz)

end DiskCovering.N27.Root.CircuitDerivatives.Circuit
end
