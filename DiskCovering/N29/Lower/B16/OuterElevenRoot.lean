module

public import DiskCovering.N29.Lower.B16.OuterElevenBook
meta import DiskCovering.N29.Lower.B16.OuterElevenBook
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block000
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block001
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block002
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block003
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block004
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block005
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block006
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block007
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block008
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block009
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block010
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block011
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block012
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block013
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block014
import DiskCovering.N29.Lower.B16.OuterElevenChecks.Block015

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Eleven
open OuterElevenChecks.Classification.SixteenRingCore.Outer.Book.Eleven (checkedBlock000 checkedBlock001 checkedBlock002 checkedBlock003 checkedBlock004 checkedBlock005 checkedBlock006 checkedBlock007 checkedBlock008 checkedBlock009 checkedBlock010 checkedBlock011 checkedBlock012 checkedBlock013 checkedBlock014 checkedBlock015 checkedBlock016 checkedBlock017 checkedBlock018 checkedBlock019 checkedBlock020 checkedBlock021 checkedBlock022 checkedBlock023 checkedBlock024 checkedBlock025 checkedBlock026 checkedBlock027 checkedBlock028 checkedBlock029 checkedBlock030 checkedBlock031 checkedBlock032 checkedBlock033 checkedBlock034 checkedBlock035 checkedBlock036 checkedBlock037 checkedBlock038 checkedBlock039 checkedBlock040 checkedBlock041 checkedBlock042 checkedBlock043 checkedBlock044 checkedBlock045 checkedBlock046 checkedBlock047 checkedBlock048 checkedBlock049 checkedBlock050 checkedBlock051 checkedBlock052 checkedBlock053 checkedBlock054 checkedBlock055 checkedBlock056 checkedBlock057 checkedBlock058 checkedBlock059 checkedBlock060 checkedBlock061 checkedBlock062 checkedBlock063 checkedBlock064 checkedBlock065 checkedBlock066 checkedBlock067 checkedBlock068 checkedBlock069 checkedBlock070 checkedBlock071 checkedBlock072)
open K11.Classification.SixteenRingCore.Outer.Book.Eleven (Id getWord)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_rows : ∀ i:Id,checked input (getWord i) i.val=true := by
  apply rows_of_slices (b := 73) (fun i : Id => checked input (getWord i) i.val) (by decide)
  intro block
  fin_cases block
  · exact checkedBlock000
  · exact checkedBlock001
  · exact checkedBlock002
  · exact checkedBlock003
  · exact checkedBlock004
  · exact checkedBlock005
  · exact checkedBlock006
  · exact checkedBlock007
  · exact checkedBlock008
  · exact checkedBlock009
  · exact checkedBlock010
  · exact checkedBlock011
  · exact checkedBlock012
  · exact checkedBlock013
  · exact checkedBlock014
  · exact checkedBlock015
  · exact checkedBlock016
  · exact checkedBlock017
  · exact checkedBlock018
  · exact checkedBlock019
  · exact checkedBlock020
  · exact checkedBlock021
  · exact checkedBlock022
  · exact checkedBlock023
  · exact checkedBlock024
  · exact checkedBlock025
  · exact checkedBlock026
  · exact checkedBlock027
  · exact checkedBlock028
  · exact checkedBlock029
  · exact checkedBlock030
  · exact checkedBlock031
  · exact checkedBlock032
  · exact checkedBlock033
  · exact checkedBlock034
  · exact checkedBlock035
  · exact checkedBlock036
  · exact checkedBlock037
  · exact checkedBlock038
  · exact checkedBlock039
  · exact checkedBlock040
  · exact checkedBlock041
  · exact checkedBlock042
  · exact checkedBlock043
  · exact checkedBlock044
  · exact checkedBlock045
  · exact checkedBlock046
  · exact checkedBlock047
  · exact checkedBlock048
  · exact checkedBlock049
  · exact checkedBlock050
  · exact checkedBlock051
  · exact checkedBlock052
  · exact checkedBlock053
  · exact checkedBlock054
  · exact checkedBlock055
  · exact checkedBlock056
  · exact checkedBlock057
  · exact checkedBlock058
  · exact checkedBlock059
  · exact checkedBlock060
  · exact checkedBlock061
  · exact checkedBlock062
  · exact checkedBlock063
  · exact checkedBlock064
  · exact checkedBlock065
  · exact checkedBlock066
  · exact checkedBlock067
  · exact checkedBlock068
  · exact checkedBlock069
  · exact checkedBlock070
  · exact checkedBlock071
  · exact checkedBlock072
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Eleven
