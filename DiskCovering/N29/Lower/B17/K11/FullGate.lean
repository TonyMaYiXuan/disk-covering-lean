module

public import DiskCovering.N29.Lower.B17.K11.Actual
public import DiskCovering.N29.Lower.B17.K11.JumpRoot
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseGate
public import DiskCovering.N29.Lower.B17.K11.ShellTrueTrueGate
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block000
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block001
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block002
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block003
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block004
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block005
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block006
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block007
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block008
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block009
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block010
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block011
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block012
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block013
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block014
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block015
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block016
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block017
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block018
public import DiskCovering.N29.Lower.B17.K11.FullGateBlocks.Block019

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
open DiskCovering.N29.Lower.B17.K11.FullGateBlocks

theorem ordinary_false : chartRun scheduled .ordinary false false = true :=
  chartRun_of_chartBranch (chartBranch_split (path := [])
    (chartBranch_split (path := [false]) Block000.checked Block001.checked)
    (chartBranch_split (path := [true]) Block002.checked Block003.checked))

theorem ordinary_true : chartRun scheduled .ordinary true true = true :=
  chartRun_of_chartBranch (chartBranch_split (path := [])
    (chartBranch_split (path := [false]) Block004.checked Block005.checked)
    (chartBranch_split (path := [true]) Block006.checked Block007.checked))

theorem shell_false_false : chartRun scheduled .shell false false = true :=
  chartRun_of_chartBranch (chartBranch_split (path := [])
    (chartBranch_split (path := [false]) Block008.checked Block009.checked)
    (chartBranch_split (path := [true]) Block010.checked Block011.checked))

theorem shell_false_true : chartRun scheduled .shell false true = true :=
  chartRun_of_chartBranch (chartBranch_split (path := [])
    (chartBranch_split (path := [false]) Block012.checked Block013.checked)
    (chartBranch_split (path := [true]) Block014.checked Block015.checked))

theorem jump_true : chartRun scheduled .jump true true = true :=
  chartRun_of_chartBranch (chartBranch_split (path := [])
    (chartBranch_split (path := [false]) Block016.checked Block017.checked)
    (chartBranch_split (path := [true]) Block018.checked Block019.checked))

/-- The complete common 5D check, separate from the verified-address entry
points. Replay after local cost feedback. -/
theorem seven_chart_roots : otherSeven scheduled=true := by
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true fun p => ?_, jump_true⟩
  cases p
  · refine ⟨ordinary_false, fun q => ?_⟩
    cases q
    · exact shell_false_false
    · exact shell_false_true
  · refine ⟨ordinary_true, fun q => ?_⟩
    cases q
    · exact shell_true_false
    · exact shell_true_true

theorem full_chart_root : Certified scheduled :=
  all_of_seven (fun _ h g e=>JumpCover.all_unmarked_jumps h g e) seven_chart_roots

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
