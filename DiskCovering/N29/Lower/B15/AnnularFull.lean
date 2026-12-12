module

public import DiskCovering.N29.Lower.B15.AnnularPrefix
meta import DiskCovering.N29.Lower.B15.AnnularPrefix
import DiskCovering.N29.Lower.B15.AnnularChecks.Block000
import DiskCovering.N29.Lower.B15.AnnularChecks.Block001
import DiskCovering.N29.Lower.B15.AnnularChecks.Block002
import DiskCovering.N29.Lower.B15.AnnularChecks.Block003
import DiskCovering.N29.Lower.B15.AnnularChecks.Block004
import DiskCovering.N29.Lower.B15.AnnularChecks.Block005
import DiskCovering.N29.Lower.B15.AnnularChecks.Block006
import DiskCovering.N29.Lower.B15.AnnularChecks.Block007
import DiskCovering.N29.Lower.B15.AnnularChecks.Block008
import DiskCovering.N29.Lower.B15.AnnularChecks.Block009
import DiskCovering.N29.Lower.B15.AnnularChecks.Block010
import DiskCovering.N29.Lower.B15.AnnularChecks.Block011
import DiskCovering.N29.Lower.B15.AnnularChecks.Block012
import DiskCovering.N29.Lower.B15.AnnularChecks.Block013
import DiskCovering.N29.Lower.B15.AnnularChecks.Block014
import DiskCovering.N29.Lower.B15.AnnularChecks.Block015

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.AnnularPrice
open AnnularChecks.Classification.AnnularPrice (checkBlock000 checkBlock001 checkBlock002 checkBlock003 checkBlock004 checkBlock005 checkBlock006 checkBlock007 checkBlock008 checkBlock009 checkBlock010 checkBlock011 checkBlock012 checkBlock013 checkBlock014 checkBlock015 checkBlock016 checkBlock017 checkBlock018 checkBlock019 checkBlock020 checkBlock021 checkBlock022 checkBlock023 checkBlock024 checkBlock025 checkBlock026 checkBlock027 checkBlock028 checkBlock029 checkBlock030 checkBlock031 checkBlock032 checkBlock033 checkBlock034 checkBlock035 checkBlock036 checkBlock037 checkBlock038 checkBlock039 checkBlock040 checkBlock041 checkBlock042 checkBlock043 checkBlock044 checkBlock045 checkBlock046 checkBlock047 checkBlock048 checkBlock049 checkBlock050 checkBlock051 checkBlock052 checkBlock053 checkBlock054 checkBlock055 checkBlock056 checkBlock057 checkBlock058 checkBlock059 checkBlock060 checkBlock061 checkBlock062 checkBlock063)
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners price15 run turns)

private theorem blocks : ∀ code : Fin (2^6),
    prefixCheck price15 owners owners turns code.val 6 66 = true ∧
    prefixCheck paired15 owners owners turns code.val 6 70 = true := by
  intro code
  fin_cases code
  · exact checkBlock000
  · exact checkBlock001
  · exact checkBlock002
  · exact checkBlock003
  · exact checkBlock004
  · exact checkBlock005
  · exact checkBlock006
  · exact checkBlock007
  · exact checkBlock008
  · exact checkBlock009
  · exact checkBlock010
  · exact checkBlock011
  · exact checkBlock012
  · exact checkBlock013
  · exact checkBlock014
  · exact checkBlock015
  · exact checkBlock016
  · exact checkBlock017
  · exact checkBlock018
  · exact checkBlock019
  · exact checkBlock020
  · exact checkBlock021
  · exact checkBlock022
  · exact checkBlock023
  · exact checkBlock024
  · exact checkBlock025
  · exact checkBlock026
  · exact checkBlock027
  · exact checkBlock028
  · exact checkBlock029
  · exact checkBlock030
  · exact checkBlock031
  · exact checkBlock032
  · exact checkBlock033
  · exact checkBlock034
  · exact checkBlock035
  · exact checkBlock036
  · exact checkBlock037
  · exact checkBlock038
  · exact checkBlock039
  · exact checkBlock040
  · exact checkBlock041
  · exact checkBlock042
  · exact checkBlock043
  · exact checkBlock044
  · exact checkBlock045
  · exact checkBlock046
  · exact checkBlock047
  · exact checkBlock048
  · exact checkBlock049
  · exact checkBlock050
  · exact checkBlock051
  · exact checkBlock052
  · exact checkBlock053
  · exact checkBlock054
  · exact checkBlock055
  · exact checkBlock056
  · exact checkBlock057
  · exact checkBlock058
  · exact checkBlock059
  · exact checkBlock060
  · exact checkBlock061
  · exact checkBlock062
  · exact checkBlock063

theorem fifteen_checked : run price15 owners owners turns 66=true :=
  (prefixCheck_iff price15 owners owners turns 6 66).mpr (fun code => (blocks code).1)

theorem cluster_checked : run paired15 owners owners turns 70=true :=
  (prefixCheck_iff paired15 owners owners turns 6 70).mpr (fun code => (blocks code).2)

end DiskCovering.N29.Lower.B15.Classification.AnnularPrice
