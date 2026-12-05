module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound00
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound01
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound02
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound03
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound04
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound05
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound06
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound07
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound08
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound09
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound10
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound11
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound12
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound13
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound14
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound15
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Checks
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

noncomputable def entries (z : Root.Vector) : Matrix (Fin 16) (Fin 16) ℝ :=
  ![![v1073 z, v1075 z, v1077 z, v1073 z, v1073 z, v1073 z, v1079 z, v1077 z, v1073 z, v1073 z, v1073 z, v1073 z, v1073 z, v1073 z, v1073 z, v1073 z], ![v1083 z, v1083 z, v1083 z, v1083 z, v1083 z, v1085 z, v1083 z, v1083 z, v1087 z, v1083 z, v1083 z, v1083 z, v1083 z, v1083 z, v1083 z, v1083 z], ![v1093 z, v1093 z, v1093 z, v1095 z, v1093 z, v1093 z, v1093 z, v1093 z, v1093 z, v1097 z, v1093 z, v1093 z, v1093 z, v1093 z, v1093 z, v1093 z], ![v1101 z, v1101 z, v1101 z, v1101 z, v1105 z, v1101 z, v1101 z, v1101 z, v1101 z, v1107 z, v1101 z, v1101 z, v1101 z, v1101 z, v1101 z, v1101 z], ![v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1115 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z], ![v1119 z, v1119 z, v1119 z, v1119 z, v1119 z, v1121 z, v1119 z, v1119 z, v1119 z, v1119 z, v1123 z, v1119 z, v1119 z, v1119 z, v1119 z, v1119 z], ![v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1129 z, v1127 z, v1127 z, v1127 z, v1127 z], ![v1133 z, v1133 z, v1133 z, v1133 z, v1137 z, v1133 z, v1133 z, v1133 z, v1133 z, v1133 z, v1133 z, v1139 z, v1133 z, v1133 z, v1133 z, v1133 z], ![v1143 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z], ![v1151 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1157 z, v1159 z, v1155 z, v1155 z], ![v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1165 z, v1167 z, v1163 z, v1163 z], ![v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1171 z, v1173 z], ![v1177 z, v1183 z, v1183 z, v1183 z, v1187 z, v1183 z, v1189 z, v1191 z, v1194 z, v1183 z, v1183 z, v1183 z, v1183 z, v1183 z, v1183 z, v1183 z], ![v1205 z, v1209 z, v1209 z, v1209 z, v1215 z, v1209 z, v1217 z, v1219 z, v1222 z, v1209 z, v1209 z, v1209 z, v1209 z, v1209 z, v1209 z, v1209 z], ![v1232 z, v1236 z, v1239 z, v1240 z, v1240 z, v1240 z, v1241 z, v1242 z, v1240 z, v1240 z, v1240 z, v1240 z, v1245 z, v1239 z, v1240 z, v1240 z], ![v1251 z, v1255 z, v1258 z, v1259 z, v1259 z, v1259 z, v1260 z, v1261 z, v1259 z, v1259 z, v1259 z, v1259 z, v1259 z, v1259 z, v1264 z, v1267 z]]

theorem entries_contained (z : Root.Vector) (hz : Root.InBox z) (i j : Fin 16) :
    Interval.Contains (boxes i j) (entries z i j) := by
  fin_cases i
  · exact contains0 z hz j
  · exact contains1 z hz j
  · exact contains2 z hz j
  · exact contains3 z hz j
  · exact contains4 z hz j
  · exact contains5 z hz j
  · exact contains6 z hz j
  · exact contains7 z hz j
  · exact contains8 z hz j
  · exact contains9 z hz j
  · exact contains10 z hz j
  · exact contains11 z hz j
  · exact contains12 z hz j
  · exact contains13 z hz j
  · exact contains14 z hz j
  · exact contains15 z hz j

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
