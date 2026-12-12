module

public import DiskCovering.N27.Lower.Candidate.Blocks.ResponseCheckAll
public import DiskCovering.N27.Lower.Candidate.Blocks.WeightCheckAll
public import DiskCovering.N27.Lower.Candidate.Blocks.PairCheckAll
public import DiskCovering.N27.Lower.Candidate.Blocks.AngleFacts

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.ResponseData
open DiskCovering.N27.Lower.Candidate.ResponseData (aBar fBar inverseCheck responseCheck weightCheck)

open scoped Matrix BigOperators
open Exact.Interval

theorem weight_check : weightCheck := by
  rintro (⟨i,j⟩ | ⟨i,j⟩)
  · fin_cases i <;> fin_cases j
    · exact w0
    · exact w1
    · exact w2
    · exact w3
    · exact w4
    · exact w5
    · exact w6
    · exact w7
    · exact w8
    · exact w9
    · exact w10
    · exact w11
    · exact w12
    · exact w13
    · exact w14
    · exact w15
    · exact w16
    · exact w17
    · exact w18
    · exact w19
    · exact w20
    · exact w21
    · exact w22
    · exact w23
    · exact w24
    · exact w25
    · exact w26
    · exact w27
    · exact w28
    · exact w29
  · fin_cases i <;> fin_cases j
    · exact w30
    · exact w31
    · exact w32
    · exact w33
    · exact w34
    · exact w35
    · exact w36
    · exact w37
    · exact w38
    · exact w39
    · exact w40
    · exact w41
    · exact w42
    · exact w43
    · exact w44
    · exact w45
    · exact w46
    · exact w47
    · exact w48
    · exact w49
    · exact w50
    · exact w51
    · exact w52
    · exact w53
    · exact w54
    · exact w55
    · exact w56
    · exact w57
    · exact w58
    · exact w59
    · exact w60
    · exact w61
    · exact w62
    · exact w63
    · exact w64
    · exact w65
    · exact w66
    · exact w67
    · exact w68
    · exact w69
    · exact w70
    · exact w71
    · exact w72
    · exact w73
    · exact w74
    · exact w75
    · exact w76
    · exact w77
    · exact w78
    · exact w79
    · exact w80
    · exact w81
    · exact w82
    · exact w83
    · exact w84
    · exact w85
    · exact w86
    · exact w87
    · exact w88
    · exact w89
    · exact w90
    · exact w91
    · exact w92

theorem aRead : aTable.get = aBar := by
  have materialized : aTable.get = aSource := Exact.Certificate.FiniteTable.materialize_get _
  refine Eq.trans materialized ?_
  funext i j
  fin_cases i
  · exact aeq0 j
  · exact aeq1 j
  · exact aeq2 j
  · exact aeq3 j
  · exact aeq4 j
  · exact aeq5 j
  · exact aeq6 j
  · exact aeq7 j
  · exact aeq8 j
  · exact aeq9 j
  · exact aeq10 j
  · exact aeq11 j
  · exact aeq12 j
  · exact aeq13 j
  · exact aeq14 j
  · exact aeq15 j
  · exact aeq16 j
  · exact aeq17 j
  · exact aeq18 j
  · exact aeq19 j
  · exact aeq20 j
  · exact aeq21 j
  · exact aeq22 j
  · exact aeq23 j
  · exact aeq24 j
  · exact aeq25 j
  · exact aeq26 j
  · exact aeq27 j
  · exact aeq28 j
  · exact aeq29 j
  · exact aeq30 j
  · exact aeq31 j
  · exact aeq32 j
  · exact aeq33 j
  · exact aeq34 j
  · exact aeq35 j
  · exact aeq36 j
  · exact aeq37 j
  · exact aeq38 j
  · exact aeq39 j
  · exact aeq40 j
  · exact aeq41 j
  · exact aeq42 j
  · exact aeq43 j
  · exact aeq44 j
  · exact aeq45 j
  · exact aeq46 j
  · exact aeq47 j

theorem fRead : fTable.get = fBar := by
  have materialized : fTable.get = fSource := Exact.Certificate.FiniteTable.materialize_get _
  refine Eq.trans materialized ?_
  funext i j
  fin_cases i
  · exact feq0 j
  · exact feq1 j
  · exact feq2 j
  · exact feq3 j
  · exact feq4 j
  · exact feq5 j
  · exact feq6 j
  · exact feq7 j
  · exact feq8 j
  · exact feq9 j
  · exact feq10 j
  · exact feq11 j
  · exact feq12 j
  · exact feq13 j
  · exact feq14 j
  · exact feq15 j
  · exact feq16 j
  · exact feq17 j
  · exact feq18 j
  · exact feq19 j
  · exact feq20 j
  · exact feq21 j
  · exact feq22 j
  · exact feq23 j
  · exact feq24 j
  · exact feq25 j
  · exact feq26 j
  · exact feq27 j
  · exact feq28 j
  · exact feq29 j
  · exact feq30 j
  · exact feq31 j
  · exact feq32 j
  · exact feq33 j
  · exact feq34 j
  · exact feq35 j
  · exact feq36 j
  · exact feq37 j
  · exact feq38 j
  · exact feq39 j
  · exact feq40 j
  · exact feq41 j
  · exact feq42 j
  · exact feq43 j
  · exact feq44 j
  · exact feq45 j
  · exact feq46 j
  · exact feq47 j

theorem inverse_check : inverseCheck := by
  intro i
  have h : InverseAt i := by
    fin_cases i
    · exact ic0
    · exact ic1
    · exact ic2
    · exact ic3
    · exact ic4
    · exact ic5
    · exact ic6
    · exact ic7
    · exact ic8
    · exact ic9
    · exact ic10
    · exact ic11
    · exact ic12
    · exact ic13
    · exact ic14
    · exact ic15
    · exact ic16
    · exact ic17
    · exact ic18
    · exact ic19
    · exact ic20
    · exact ic21
    · exact ic22
    · exact ic23
    · exact ic24
    · exact ic25
    · exact ic26
    · exact ic27
    · exact ic28
    · exact ic29
    · exact ic30
    · exact ic31
    · exact ic32
    · exact ic33
    · exact ic34
    · exact ic35
    · exact ic36
    · exact ic37
    · exact ic38
    · exact ic39
    · exact ic40
    · exact ic41
    · exact ic42
    · exact ic43
    · exact ic44
    · exact ic45
    · exact ic46
    · exact ic47
  simpa only [InverseAt, yRead, aRead] using h

theorem response_check : responseCheck := by
  intro i
  have h : ResponseAt i := by
    fin_cases i
    · exact rc0
    · exact rc1
    · exact rc2
    · exact rc3
    · exact rc4
    · exact rc5
    · exact rc6
    · exact rc7
    · exact rc8
    · exact rc9
    · exact rc10
    · exact rc11
    · exact rc12
    · exact rc13
    · exact rc14
    · exact rc15
    · exact rc16
    · exact rc17
    · exact rc18
    · exact rc19
    · exact rc20
    · exact rc21
    · exact rc22
    · exact rc23
    · exact rc24
    · exact rc25
    · exact rc26
    · exact rc27
    · exact rc28
    · exact rc29
    · exact rc30
    · exact rc31
    · exact rc32
    · exact rc33
    · exact rc34
    · exact rc35
    · exact rc36
    · exact rc37
    · exact rc38
    · exact rc39
    · exact rc40
    · exact rc41
    · exact rc42
    · exact rc43
    · exact rc44
    · exact rc45
    · exact rc46
    · exact rc47
  simpa only [ResponseAt, tRead, fRead, aRead] using h

end DiskCovering.N27.Lower.Candidate.Blocks.ResponseData
end

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.ResponseBounds

theorem coefficient_check (e : Fin 105) : CoefficientAt e := by
  fin_cases e
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4
  · exact k5
  · exact k6
  · exact k7
  · exact k8
  · exact k9
  · exact k10
  · exact k11
  · exact k12
  · exact k13
  · exact k14
  · exact k15
  · exact k16
  · exact k17
  · exact k18
  · exact k19
  · exact k20
  · exact k21
  · exact k22
  · exact k23
  · exact k24
  · exact k25
  · exact k26
  · exact k27
  · exact k28
  · exact k29
  · exact k30
  · exact k31
  · exact k32
  · exact k33
  · exact k34
  · exact k35
  · exact k36
  · exact k37
  · exact k38
  · exact k39
  · exact k40
  · exact k41
  · exact k42
  · exact k43
  · exact k44
  · exact k45
  · exact k46
  · exact k47
  · exact k48
  · exact k49
  · exact k50
  · exact k51
  · exact k52
  · exact k53
  · exact k54
  · exact k55
  · exact k56
  · exact k57
  · exact k58
  · exact k59
  · exact k60
  · exact k61
  · exact k62
  · exact k63
  · exact k64
  · exact k65
  · exact k66
  · exact k67
  · exact k68
  · exact k69
  · exact k70
  · exact k71
  · exact k72
  · exact k73
  · exact k74
  · exact k75
  · exact k76
  · exact k77
  · exact k78
  · exact k79
  · exact k80
  · exact k81
  · exact k82
  · exact k83
  · exact k84
  · exact k85
  · exact k86
  · exact k87
  · exact k88
  · exact k89
  · exact k90
  · exact k91
  · exact k92
  · exact k93
  · exact k94
  · exact k95
  · exact k96
  · exact k97
  · exact k98
  · exact k99
  · exact k100
  · exact k101
  · exact k102
  · exact k103
  · exact k104

end DiskCovering.N27.Lower.Candidate.Blocks.ResponseBounds
end
