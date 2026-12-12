module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedPrepared
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part00
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part01
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part02
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part03
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part04
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part05
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part06
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part07
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part08
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part09
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part10
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part11
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part12
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part13
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part14
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part15
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part16
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part17
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part18
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part19
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part20
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part21
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part22
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part23
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part24
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part25
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part26
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part27
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part28
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part29
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part30
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part31
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part32
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part33
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part34
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part35
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part36

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExit
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks

private theorem dispatch_00_02 (m : Fin 664) (hm : m.val ∈ (Part00.models ++ Part01.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part00.shard m hl
  · exact Part01.shard m hr

private theorem dispatch_02_04 (m : Fin 664) (hm : m.val ∈ (Part02.models ++ Part03.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part02.shard m hl
  · exact Part03.shard m hr

private theorem dispatch_00_04 (m : Fin 664) (hm : m.val ∈ ((Part00.models ++ Part01.models) ++ (Part02.models ++ Part03.models))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact dispatch_00_02 m hl
  · exact dispatch_02_04 m hr

private theorem dispatch_04_06 (m : Fin 664) (hm : m.val ∈ (Part04.models ++ Part05.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part04.shard m hl
  · exact Part05.shard m hr

private theorem dispatch_07_09 (m : Fin 664) (hm : m.val ∈ (Part07.models ++ Part08.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part07.shard m hl
  · exact Part08.shard m hr

private theorem dispatch_06_09 (m : Fin 664) (hm : m.val ∈ (Part06.models ++ (Part07.models ++ Part08.models))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part06.shard m hl
  · exact dispatch_07_09 m hr

private theorem dispatch_04_09 (m : Fin 664) (hm : m.val ∈ ((Part04.models ++ Part05.models) ++ (Part06.models ++ (Part07.models ++ Part08.models)))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact dispatch_04_06 m hl
  · exact dispatch_06_09 m hr

private theorem dispatch_00_09 (m : Fin 664) (hm : m.val ∈ (((Part00.models ++ Part01.models) ++ (Part02.models ++ Part03.models)) ++ ((Part04.models ++ Part05.models) ++ (Part06.models ++ (Part07.models ++ Part08.models))))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact dispatch_00_04 m hl
  · exact dispatch_04_09 m hr

private theorem dispatch_09_11 (m : Fin 664) (hm : m.val ∈ (Part09.models ++ Part10.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part09.shard m hl
  · exact Part10.shard m hr

private theorem dispatch_11_13 (m : Fin 664) (hm : m.val ∈ (Part11.models ++ Part12.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part11.shard m hl
  · exact Part12.shard m hr

private theorem dispatch_09_13 (m : Fin 664) (hm : m.val ∈ ((Part09.models ++ Part10.models) ++ (Part11.models ++ Part12.models))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact dispatch_09_11 m hl
  · exact dispatch_11_13 m hr

private theorem dispatch_13_15 (m : Fin 664) (hm : m.val ∈ (Part13.models ++ Part14.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part13.shard m hl
  · exact Part14.shard m hr

private theorem dispatch_16_18 (m : Fin 664) (hm : m.val ∈ (Part16.models ++ Part17.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part16.shard m hl
  · exact Part17.shard m hr

private theorem dispatch_15_18 (m : Fin 664) (hm : m.val ∈ (Part15.models ++ (Part16.models ++ Part17.models))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part15.shard m hl
  · exact dispatch_16_18 m hr

private theorem dispatch_13_18 (m : Fin 664) (hm : m.val ∈ ((Part13.models ++ Part14.models) ++ (Part15.models ++ (Part16.models ++ Part17.models)))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact dispatch_13_15 m hl
  · exact dispatch_15_18 m hr

private theorem dispatch_09_18 (m : Fin 664) (hm : m.val ∈ (((Part09.models ++ Part10.models) ++ (Part11.models ++ Part12.models)) ++ ((Part13.models ++ Part14.models) ++ (Part15.models ++ (Part16.models ++ Part17.models))))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact dispatch_09_13 m hl
  · exact dispatch_13_18 m hr

private theorem dispatch_00_18 (m : Fin 664) (hm : m.val ∈ ((((Part00.models ++ Part01.models) ++ (Part02.models ++ Part03.models)) ++ ((Part04.models ++ Part05.models) ++ (Part06.models ++ (Part07.models ++ Part08.models)))) ++ (((Part09.models ++ Part10.models) ++ (Part11.models ++ Part12.models)) ++ ((Part13.models ++ Part14.models) ++ (Part15.models ++ (Part16.models ++ Part17.models)))))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact dispatch_00_09 m hl
  · exact dispatch_09_18 m hr

private theorem dispatch_18_20 (m : Fin 664) (hm : m.val ∈ (Part18.models ++ Part19.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part18.shard m hl
  · exact Part19.shard m hr

private theorem dispatch_20_22 (m : Fin 664) (hm : m.val ∈ (Part20.models ++ Part21.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part20.shard m hl
  · exact Part21.shard m hr

private theorem dispatch_18_22 (m : Fin 664) (hm : m.val ∈ ((Part18.models ++ Part19.models) ++ (Part20.models ++ Part21.models))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact dispatch_18_20 m hl
  · exact dispatch_20_22 m hr

private theorem dispatch_22_24 (m : Fin 664) (hm : m.val ∈ (Part22.models ++ Part23.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part22.shard m hl
  · exact Part23.shard m hr

private theorem dispatch_25_27 (m : Fin 664) (hm : m.val ∈ (Part25.models ++ Part26.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part25.shard m hl
  · exact Part26.shard m hr

private theorem dispatch_24_27 (m : Fin 664) (hm : m.val ∈ (Part24.models ++ (Part25.models ++ Part26.models))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part24.shard m hl
  · exact dispatch_25_27 m hr

private theorem dispatch_22_27 (m : Fin 664) (hm : m.val ∈ ((Part22.models ++ Part23.models) ++ (Part24.models ++ (Part25.models ++ Part26.models)))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact dispatch_22_24 m hl
  · exact dispatch_24_27 m hr

private theorem dispatch_18_27 (m : Fin 664) (hm : m.val ∈ (((Part18.models ++ Part19.models) ++ (Part20.models ++ Part21.models)) ++ ((Part22.models ++ Part23.models) ++ (Part24.models ++ (Part25.models ++ Part26.models))))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact dispatch_18_22 m hl
  · exact dispatch_22_27 m hr

private theorem dispatch_27_29 (m : Fin 664) (hm : m.val ∈ (Part27.models ++ Part28.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part27.shard m hl
  · exact Part28.shard m hr

private theorem dispatch_30_32 (m : Fin 664) (hm : m.val ∈ (Part30.models ++ Part31.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part30.shard m hl
  · exact Part31.shard m hr

private theorem dispatch_29_32 (m : Fin 664) (hm : m.val ∈ (Part29.models ++ (Part30.models ++ Part31.models))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part29.shard m hl
  · exact dispatch_30_32 m hr

private theorem dispatch_27_32 (m : Fin 664) (hm : m.val ∈ ((Part27.models ++ Part28.models) ++ (Part29.models ++ (Part30.models ++ Part31.models)))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact dispatch_27_29 m hl
  · exact dispatch_29_32 m hr

private theorem dispatch_32_34 (m : Fin 664) (hm : m.val ∈ (Part32.models ++ Part33.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part32.shard m hl
  · exact Part33.shard m hr

private theorem dispatch_35_37 (m : Fin 664) (hm : m.val ∈ (Part35.models ++ Part36.models)) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part35.shard m hl
  · exact Part36.shard m hr

private theorem dispatch_34_37 (m : Fin 664) (hm : m.val ∈ (Part34.models ++ (Part35.models ++ Part36.models))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact Part34.shard m hl
  · exact dispatch_35_37 m hr

private theorem dispatch_32_37 (m : Fin 664) (hm : m.val ∈ ((Part32.models ++ Part33.models) ++ (Part34.models ++ (Part35.models ++ Part36.models)))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact dispatch_32_34 m hl
  · exact dispatch_34_37 m hr

private theorem dispatch_27_37 (m : Fin 664) (hm : m.val ∈ (((Part27.models ++ Part28.models) ++ (Part29.models ++ (Part30.models ++ Part31.models))) ++ ((Part32.models ++ Part33.models) ++ (Part34.models ++ (Part35.models ++ Part36.models))))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact dispatch_27_32 m hl
  · exact dispatch_32_37 m hr

private theorem dispatch_18_37 (m : Fin 664) (hm : m.val ∈ ((((Part18.models ++ Part19.models) ++ (Part20.models ++ Part21.models)) ++ ((Part22.models ++ Part23.models) ++ (Part24.models ++ (Part25.models ++ Part26.models)))) ++ (((Part27.models ++ Part28.models) ++ (Part29.models ++ (Part30.models ++ Part31.models))) ++ ((Part32.models ++ Part33.models) ++ (Part34.models ++ (Part35.models ++ Part36.models)))))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact dispatch_18_27 m hl
  · exact dispatch_27_37 m hr

private theorem dispatch_00_37 (m : Fin 664) (hm : m.val ∈ (((((Part00.models ++ Part01.models) ++ (Part02.models ++ Part03.models)) ++ ((Part04.models ++ Part05.models) ++ (Part06.models ++ (Part07.models ++ Part08.models)))) ++ (((Part09.models ++ Part10.models) ++ (Part11.models ++ Part12.models)) ++ ((Part13.models ++ Part14.models) ++ (Part15.models ++ (Part16.models ++ Part17.models))))) ++ ((((Part18.models ++ Part19.models) ++ (Part20.models ++ Part21.models)) ++ ((Part22.models ++ Part23.models) ++ (Part24.models ++ (Part25.models ++ Part26.models)))) ++ (((Part27.models ++ Part28.models) ++ (Part29.models ++ (Part30.models ++ Part31.models))) ++ ((Part32.models ++ Part33.models) ++ (Part34.models ++ (Part35.models ++ Part36.models))))))) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  rcases List.mem_append.mp hm with hl | hr
  · exact dispatch_00_18 m hl
  · exact dispatch_18_37 m hr

set_option maxRecDepth 200000 in
private theorem all_in_union : (List.range 664).all (fun k => ((((((Part00.models ++ Part01.models) ++ (Part02.models ++ Part03.models)) ++ ((Part04.models ++ Part05.models) ++ (Part06.models ++ (Part07.models ++ Part08.models)))) ++ (((Part09.models ++ Part10.models) ++ (Part11.models ++ Part12.models)) ++ ((Part13.models ++ Part14.models) ++ (Part15.models ++ (Part16.models ++ Part17.models))))) ++ ((((Part18.models ++ Part19.models) ++ (Part20.models ++ Part21.models)) ++ ((Part22.models ++ Part23.models) ++ (Part24.models ++ (Part25.models ++ Part26.models)))) ++ (((Part27.models ++ Part28.models) ++ (Part29.models ++ (Part30.models ++ Part31.models))) ++ ((Part32.models ++ Part33.models) ++ (Part34.models ++ (Part35.models ++ Part36.models))))))).contains k) = true := by
  decide

theorem closed (m : Fin 664) :
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast.modelOk m := by
  have hk := List.all_eq_true.mp all_in_union m.val (List.mem_range.mpr m.isLt)
  simp only [List.contains_eq_mem, decide_eq_true_eq] at hk
  exact dispatch_00_37 m hk

theorem excluded {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m = 30)
    (hb : M.diagram.B = 17) (one : ears M.diagram = 1) : False :=
  DiskCovering.N30.Lower.B17.MarkedEars.MarkedFinite.excluded_of M hm hb one
    (fun _ => true) (fun m _ => closed m) (fun _ => rfl)

end DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExit
