module

public import DiskCovering.N17.Lower.Candidate.StageCertificate
meta import DiskCovering.N17.Lower.Candidate.StageCertificate

@[expose] public section

/-! Generated frozen parent/child states and all original claims.
SHA256: 66d4b39d56eeb3922fc26c715c2f0b9b55dc673d2ecab10cf1c2ba66b3937377
No claim here is assumed true; Stages.lean consumes its actual proof. -/

namespace DiskCovering.N17.Lower.Candidate.Stages.Input

open Exact.Interval
set_option maxRecDepth 8192

def phase0 (i : Fin 12) : Bounds :=
  match i.val with
  | 0 => ⟨0,0⟩
  | 1 => ⟨0,(193/2000)⟩
  | 2 => ⟨(7/200),(193/1000)⟩
  | 3 => ⟨(263/2000),(579/2000)⟩
  | 4 => ⟨(57/250),(193/500)⟩
  | 5 => ⟨(649/2000),(193/400)⟩
  | 6 => ⟨(421/1000),(579/1000)⟩
  | 7 => ⟨(207/400),(1351/2000)⟩
  | 8 => ⟨(307/500),(193/250)⟩
  | 9 => ⟨(1421/2000),(1737/2000)⟩
  | 10 => ⟨(807/1000),(193/200)⟩
  | 11 => ⟨(1807/2000),1⟩
  | _ => ⟨0,0⟩

def centered0 (i : Fin 10) : Bounds :=
  match i.val with
  | 0 => ⟨0,0⟩
  | 1 => ⟨0,0⟩
  | 2 => ⟨0,0⟩
  | 3 => ⟨0,0⟩
  | 4 => ⟨0,0⟩
  | 5 => ⟨0,0⟩
  | 6 => ⟨0,0⟩
  | 7 => ⟨0,0⟩
  | 8 => ⟨0,0⟩
  | 9 => ⟨0,0⟩
  | _ => ⟨0,0⟩

def state0 : State := ⟨phase0,centered0,false⟩

def phase1 (i : Fin 12) : Bounds :=
  match i.val with
  | 0 => ⟨0,0⟩
  | 1 => ⟨(9667/200000),(79801/1000000)⟩
  | 2 => ⟨(14089/100000),(17497/100000)⟩
  | 3 => ⟨(1173/5000),(53737/200000)⟩
  | 4 => ⟨(312653/1000000),(339459/1000000)⟩
  | 5 => ⟨(403299/1000000),(215563/500000)⟩
  | 6 => ⟨(240453/500000),(508733/1000000)⟩
  | 7 => ⟨(572573/1000000),(599379/1000000)⟩
  | 8 => ⟨(643347/1000000),(84679/125000)⟩
  | 9 => ⟨(368531/500000),(385571/500000)⟩
  | 10 => ⟨(832231/1000000),(863697/1000000)⟩
  | 11 => ⟨(226497/250000),(229519/250000)⟩
  | _ => ⟨0,0⟩

def centered1 (i : Fin 10) : Bounds :=
  match i.val with
  | 0 => ⟨(-404659/1000000),(-379237/1000000)⟩
  | 1 => ⟨(-39013/125000),(-71017/250000)⟩
  | 2 => ⟨(-109197/500000),(-190353/1000000)⟩
  | 3 => ⟨(-140341/1000000),(-119579/1000000)⟩
  | 4 => ⟨(-9939/200000),(-3489/125000)⟩
  | 5 => ⟨(3489/125000),(9939/200000)⟩
  | 6 => ⟨(119579/1000000),(140341/1000000)⟩
  | 7 => ⟨(190353/1000000),(109197/500000)⟩
  | 8 => ⟨(71017/250000),(39013/125000)⟩
  | 9 => ⟨(379237/1000000),(404659/1000000)⟩
  | _ => ⟨0,0⟩

def state1 : State := ⟨phase1,centered1,true⟩

def phase2 (i : Fin 12) : Bounds :=
  match i.val with
  | 0 => ⟨0,0⟩
  | 1 => ⟨(57681/1000000),(138337/2000000)⟩
  | 2 => ⟨(38111/250000),(329163/2000000)⟩
  | 3 => ⟨(49237/200000),(517403/2000000)⟩
  | 4 => ⟨(40179/125000),(663131/2000000)⟩
  | 5 => ⟨(205943/500000),(845211/2000000)⟩
  | 6 => ⟨(488549/1000000),(998537/2000000)⟩
  | 7 => ⟨(579589/1000000),(235889/400000)⟩
  | 8 => ⟨(652453/1000000),(1329939/2000000)⟩
  | 9 => ⟨(746573/1000000),(1517421/2000000)⟩
  | 10 => ⟨(420993/500000),(1706947/2000000)⟩
  | 11 => ⟨(454453/500000),(913403/1000000)⟩
  | _ => ⟨0,0⟩

def centered2 (i : Fin 10) : Bounds :=
  match i.val with
  | 0 => ⟨(-99193/250000),(-387533/1000000)⟩
  | 1 => ⟨(-302009/1000000),(-7303/25000)⟩
  | 2 => ⟨(-52067/250000),(-99/500)⟩
  | 3 => ⟨(-133021/1000000),(-7821/62500)⟩
  | 4 => ⟨(-42567/1000000),(-2131/62500)⟩
  | 5 => ⟨(2131/62500),(42567/1000000)⟩
  | 6 => ⟨(7821/62500),(133021/1000000)⟩
  | 7 => ⟨(99/500),(52067/250000)⟩
  | 8 => ⟨(7303/25000),(302009/1000000)⟩
  | 9 => ⟨(387533/1000000),(99193/250000)⟩
  | _ => ⟨0,0⟩

def state2 : State := ⟨phase2,centered2,true⟩

def phase3 (i : Fin 12) : Bounds :=
  match i.val with
  | 0 => ⟨0,0⟩
  | 1 => ⟨(116659/2000000),(136861/2000000)⟩
  | 2 => ⟨(61237/400000),(327687/2000000)⟩
  | 3 => ⟨(493667/2000000),(515927/2000000)⟩
  | 4 => ⟨(644161/2000000),(132331/400000)⟩
  | 5 => ⟨(825069/2000000),(168747/400000)⟩
  | 6 => ⟨(195679/400000),(997061/2000000)⟩
  | 7 => ⟨(46419/80000),(1177969/2000000)⟩
  | 8 => ⟨(1306203/2000000),(1328463/2000000)⟩
  | 9 => ⟨(1494443/2000000),(303189/400000)⟩
  | 10 => ⟨(1685269/2000000),(1705471/2000000)⟩
  | 11 => ⟨(910203/1000000),(911927/1000000)⟩
  | _ => ⟨0,0⟩

def centered3 (i : Fin 10) : Bounds :=
  match i.val with
  | 0 => ⟨(-99193/250000),(-387533/1000000)⟩
  | 1 => ⟨(-302009/1000000),(-7303/25000)⟩
  | 2 => ⟨(-52067/250000),(-99/500)⟩
  | 3 => ⟨(-133021/1000000),(-7821/62500)⟩
  | 4 => ⟨(-42567/1000000),(-2131/62500)⟩
  | 5 => ⟨(2131/62500),(42567/1000000)⟩
  | 6 => ⟨(7821/62500),(133021/1000000)⟩
  | 7 => ⟨(99/500),(52067/250000)⟩
  | 8 => ⟨(7303/25000),(302009/1000000)⟩
  | 9 => ⟨(387533/1000000),(99193/250000)⟩
  | _ => ⟨0,0⟩

def state3 : State := ⟨phase3,centered3,true⟩

def state (i : Fin 4) : State :=
  match i.val with
  | 0 => state0
  | 1 => state1
  | 2 => state2
  | _ => state3

def claim (i : Fin 26) : Claim :=
  match i.val with
  | 0 => ⟨some 0,false,(404659/1000000)⟩
  | 1 => ⟨some 0,true,(-379237/1000000)⟩
  | 2 => ⟨some 1,false,(39013/125000)⟩
  | 3 => ⟨some 1,true,(-71017/250000)⟩
  | 4 => ⟨some 2,false,(109197/500000)⟩
  | 5 => ⟨some 2,true,(-190353/1000000)⟩
  | 6 => ⟨some 3,false,(140341/1000000)⟩
  | 7 => ⟨some 3,true,(-119579/1000000)⟩
  | 8 => ⟨some 4,false,(9939/200000)⟩
  | 9 => ⟨some 4,true,(-3489/125000)⟩
  | 10 => ⟨none,false,(-226497/250000)⟩
  | 11 => ⟨none,true,(229519/250000)⟩
  | 12 => ⟨some 0,false,(99193/250000)⟩
  | 13 => ⟨some 0,true,(-387533/1000000)⟩
  | 14 => ⟨some 1,false,(302009/1000000)⟩
  | 15 => ⟨some 1,true,(-7303/25000)⟩
  | 16 => ⟨some 2,false,(52067/250000)⟩
  | 17 => ⟨some 2,true,(-99/500)⟩
  | 18 => ⟨some 3,false,(133021/1000000)⟩
  | 19 => ⟨some 3,true,(-7821/62500)⟩
  | 20 => ⟨some 4,false,(42567/1000000)⟩
  | 21 => ⟨some 4,true,(-2131/62500)⟩
  | 22 => ⟨none,false,(-454453/500000)⟩
  | 23 => ⟨none,true,(913403/1000000)⟩
  | 24 => ⟨none,false,(-910203/1000000)⟩
  | 25 => ⟨none,true,(911927/1000000)⟩
  | _ => ⟨none,true,0⟩

theorem transport_checks : ∀ i : Fin 3, (state i.succ).transportCheck = true := by
  native_decide

theorem reflection_checks : ∀ i : Fin 3, (state i.succ).reflectionCheck = true := by
  native_decide

theorem centered_enabled : ∀ i : Fin 3, (state i.succ).useCentered = true := by
  native_decide

theorem first_lower (s : Fin 2) (i : Fin 5) :
    claim ⟨12*s.val+2*i.val,by omega⟩ =
      ⟨some ⟨i.val,by omega⟩,false,-((state ⟨s.val+1,by omega⟩).centered ⟨i.val,by omega⟩).lo⟩ := by
  revert s i; native_decide

theorem first_upper (s : Fin 2) (i : Fin 5) :
    claim ⟨12*s.val+2*i.val+1,by omega⟩ =
      ⟨some ⟨i.val,by omega⟩,true,((state ⟨s.val+1,by omega⟩).centered ⟨i.val,by omega⟩).hi⟩ := by
  revert s i; native_decide

theorem span_lower (s : Fin 2) : claim ⟨12*s.val+10,by omega⟩ =
    ⟨none,false,-((state ⟨s.val+1,by omega⟩).phase 11).lo⟩ := by
  revert s; native_decide

theorem span_upper (s : Fin 2) : claim ⟨12*s.val+11,by omega⟩ =
    ⟨none,true,((state ⟨s.val+1,by omega⟩).phase 11).hi⟩ := by
  revert s; native_decide

theorem last_lower : claim 24 = ⟨none,false,-(state3.phase 11).lo⟩ := by native_decide
theorem last_upper : claim 25 = ⟨none,true,(state3.phase 11).hi⟩ := by native_decide

theorem last_centered : ∀ i, state3.centered i = state2.centered i := by native_decide

theorem final_phase_binding : ∀ i : Fin 11,
    (state3.phase i.succ).lo = (DiskCovering.N17.Lower.Candidate.Localization.actual i).lo ∧
    (state3.phase i.succ).hi = (DiskCovering.N17.Lower.Candidate.Localization.actual i).hi := by native_decide

end DiskCovering.N17.Lower.Candidate.Stages.Input
