module

public import DiskCovering.N29.Lower.B17.Valence.Port

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.FanRate
open Valence.B17Unit22.ValenceBudget.FanRate (Pack)
open Fan.B17Unit22.FanLedger Fan.B17Unit22.FanProduct Fan.B17Unit22.FanPort Exact.Interval.ScalarTrigInterval Exact.Interval
private theorem rebound {S U : Bounds} {A B v w d : ℚ} (old : Fan.B17Unit22.FanPort.guard S U A B v=true)
    (shift : v-d*piBounds.hi*B≤w) : guardAt (eta-d) S U A B w=true := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,last⟩:=of_decide_eq_true old
  apply decide_eq_true
  exact ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,by linarith only [last,shift]⟩
/-- The same original endpoint ray is valid at every angular rate. Its guard is affine in the coefficient. -/
theorem all_ports (t : Pack) : t.portOK=true := by
  unfold Valence.B17Unit22.ValenceBudget.FanRate.Pack.portOK
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro a _
  by_cases blank0 : blank (fullShell i) (Fan.B17Unit22.FanPort.owners a)=true
  · simp [blank0]
  by_cases sharp : record i a%2=1
  · have original : Fan.B17Unit22.FanPort.guard (fullShell i) (Fan.B17Unit22.FanPort.owners a) (phaseA (record i a)) (phaseB (record i a)) ((Fan.B17Unit22.FanPort.half i a:ℚ)/unit)=true := by
      simpa [sharpCheck,blank0,sharp] using domain_checked.2.2 i a
    have extended : guardAt t.k (fullShell i) (Fan.B17Unit22.FanPort.owners a) (phaseA (record i a)) (phaseB (record i a)) ((t.half i a:ℚ)/unit)=true := by
      apply rebound original
      have rounding:=Int.le_ceil (-t.delta*piBounds.hi*unit*phaseB (record i a))
      simp only [Valence.B17Unit22.ValenceBudget.FanRate.Pack.half,ite_eq_right blank0,ite_eq_left sharp,Int.cast_add,Int.cast_natCast]
      norm_num [unit] at rounding ⊢
      nlinarith only [rounding]
    simpa [blank0,sharp] using extended
  · have even : record i a%2=0 := by omega
    simp [even]
end DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.FanRate
