module

public import DiskCovering.N27.Upper.Ranges.Part00
meta import DiskCovering.N27.Upper.Ranges.Part00
public import DiskCovering.N27.Upper.RangeData.Part00
meta import DiskCovering.N27.Upper.RangeData.Part00
public import DiskCovering.N27.Upper.RangeData.Part01
meta import DiskCovering.N27.Upper.RangeData.Part01

@[expose] public section

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b1021 b1022 b1023 b1024 b1025 b1026 b1027 b1028 b1029 b1030 b1031 b1032 b1033 b1034 b1035 b1036 b1037 b1038 b1039 b1040 b1041 b1042 b1043 b1044 b1045 b1046 b1047 b1048 b1049 b1050 b1051 b1052 b1053 b1054 b1055 b1056 b1057 b1058 b1059 b1060 b1061 b1062 b1063 b1064 b1065 b1066 b1067 b1068 b1069 b1070 b1071 b1072 b1073 b1074 b1075 b1076 b1077 b1078 b1079 b1080 b1081 b1082 b1083 b1084 b1085 b1086 b1087 b1088 b1089 b1090 b1091 b1092 b1093 b1094 b1095 b1096 b1097 b1098 b1099 b1100 b1101 b1102 b1103 b1104 b1105 b1106 b1107 b1108 b1109 b1110 b1111 b1112 b1113 b1114 b1115 b1116 b1117 b1118 b1119 b1120 b1121 b1122 b1123 b1124 b1125 b1126 b1127 b1128 b1129 b1130 b1131 b1132 b1133 b1134 b1135 b1136 b1137 b1138 b1139 b1140 b1141 b1142 b1143 b1144 b1145 b1146 b1147 b1148 b1149 b1150 b1151 b235 b238 b242 b250 b258 b262 b266 b270 b273 b276 b278 b280 b289 b290 b292 b294 b981 b982)
open DiskCovering.N27.Upper.Circuit (u1024 u1025 u1026 u1027 u1028 u1029 u1030 u1031 u1032 u1033 u1034 u1035 u1036 u1037 u1038 u1039 u1040 u1041 u1042 u1043 u1044 u1045 u1046 u1047 u1048 u1049 u1050 u1051 u1052 u1053 u1054 u1055 u1056 u1057 u1058 u1059 u1060 u1061 u1062 u1063 u1064 u1065 u1066 u1067 u1068 u1069 u1070 u1071 u1072 u1073 u1074 u1075 u1076 u1077 u1078 u1079 u1080 u1081 u1082 u1083 u1084 u1085 u1086 u1087 u1088 u1089 u1090 u1091 u1092 u1093 u1094 u1095 u1096 u1097 u1098 u1099 u1100 u1101 u1102 u1103 u1104 u1105 u1106 u1107 u1108 u1109 u1110 u1111 u1112 u1113 u1114 u1115 u1116 u1117 u1118 u1119 u1120 u1121 u1122 u1123 u1124 u1125 u1126 u1127 u1128 u1129 u1130 u1131 u1132 u1133 u1134 u1135 u1136 u1137 u1138 u1139 u1140 u1141 u1142 u1143 u1144 u1145 u1146 u1147 u1148 u1149 u1150 u1151)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block008

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add b238 b1023 b1024,
  .add b278 b1021 b1025,
  .add b280 b1023 b1026,
  .mul b1022 b1026 b1027,
  .mul b1024 b1025 b1028,
  .neg b1028 b1029,
  .add b1027 b1029 b1030,
  .add b266 b981 b1031,
  .neg b280 b1032,
  .add b289 b1032 b1033,
  .add b238 b1032 b1034,
  .mul b1031 b1034 b1035,
  .mul b1033 b982 b1036,
  .neg b1036 b1037,
  .add b1035 b1037 b1038,
  .add b273 b981 b1039,
  .add b276 b1032 b1040,
  .mul b982 b1040 b1041,
  .mul b1034 b1039 b1042,
  .neg b1042 b1043,
  .add b1041 b1043 b1044,
  .mul b1031 b1040 b1045,
  .mul b1033 b1039 b1046,
  .neg b1046 b1047,
  .add b1045 b1047 b1048,
  .add b273 b1021 b1049,
  .add b276 b1023 b1050,
  .mul b1022 b1050 b1051,
  .mul b1024 b1049 b1052,
  .neg b1052 b1053,
  .add b1051 b1053 b1054,
  .neg b273 b1055,
  .add b266 b1055 b1056,
  .neg b276 b1057,
  .add b289 b1057 b1058,
  .add b235 b1055 b1059,
  .add b238 b1057 b1060,
  .mul b1056 b1060 b1061,
  .mul b1058 b1059 b1062,
  .neg b1062 b1063,
  .add b1061 b1063 b1064,
  .add b270 b1057 b1065,
  .mul b1059 b1065 b1066,
  .mul b1060 b1056 b1067,
  .neg b1067 b1068,
  .add b1066 b1068 b1069,
  .mul b1056 b1065 b1070,
  .mul b1058 b1056 b1071,
  .neg b1071 b1072,
  .add b1070 b1072 b1073,
  .add b266 b1021 b1074,
  .add b270 b1023 b1075,
  .mul b1022 b1075 b1076,
  .mul b1024 b1074 b1077,
  .neg b1077 b1078,
  .add b1076 b1078 b1079,
  .neg b270 b1080,
  .add b289 b1080 b1081,
  .add b238 b1080 b1082,
  .mul b1074 b1082 b1083,
  .mul b1081 b1022 b1084,
  .neg b1084 b1085,
  .add b1083 b1085 b1086,
  .add b258 b1021 b1087,
  .add b262 b1080 b1088,
  .mul b1022 b1088 b1089,
  .mul b1082 b1087 b1090,
  .neg b1090 b1091,
  .add b1089 b1091 b1092,
  .mul b1074 b1088 b1093,
  .mul b1081 b1087 b1094,
  .neg b1094 b1095,
  .add b1093 b1095 b1096,
  .add b262 b1023 b1097,
  .mul b1022 b1097 b1098,
  .mul b1024 b1087 b1099,
  .neg b1099 b1100,
  .add b1098 b1100 b1101,
  .add b290 b1023 b1102,
  .mul b1087 b1024 b1103,
  .mul b1102 b1022 b1104,
  .neg b1104 b1105,
  .add b1103 b1105 b1106,
  .mul b1087 b1097 b1107,
  .mul b1102 b1087 b1108,
  .neg b1108 b1109,
  .add b1107 b1109 b1110,
  .neg b258 b1111,
  .add b235 b1111 b1112,
  .neg b290 b1113,
  .add b238 b1113 b1114,
  .add b258 b1111 b1115,
  .add b262 b1113 b1116,
  .mul b1112 b1116 b1117,
  .mul b1114 b1115 b1118,
  .neg b1118 b1119,
  .add b1117 b1119 b1120,
  .add b250 b1111 b1121,
  .add b292 b1113 b1122,
  .mul b1121 b1114 b1123,
  .mul b1122 b1112 b1124,
  .neg b1124 b1125,
  .add b1123 b1125 b1126,
  .mul b1121 b1116 b1127,
  .mul b1122 b1115 b1128,
  .neg b1128 b1129,
  .add b1127 b1129 b1130,
  .neg b250 b1131,
  .add b235 b1131 b1132,
  .neg b292 b1133,
  .add b238 b1133 b1134,
  .add b258 b1131 b1135,
  .add b262 b1133 b1136,
  .mul b1132 b1136 b1137,
  .mul b1134 b1135 b1138,
  .neg b1138 b1139,
  .add b1137 b1139 b1140,
  .add b242 b1131 b1141,
  .add b294 b1133 b1142,
  .mul b1141 b1134 b1143,
  .mul b1142 b1132 b1144,
  .neg b1144 b1145,
  .add b1143 b1145 b1146,
  .mul b1141 b1136 b1147,
  .mul b1142 b1135 b1148,
  .neg b1148 b1149,
  .add b1147 b1149 b1150,
  .neg b242 b1151]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block008

theorem range1024 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1024 (u1024 z) :=
  Exact.Interval.add (Block008.row_sound (0 : Fin 128)) (range238 z hz) (range1023 z hz)

theorem range1025 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1025 (u1025 z) :=
  Exact.Interval.add (Block008.row_sound (1 : Fin 128)) (range278 z hz) (range1021 z hz)

theorem range1026 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1026 (u1026 z) :=
  Exact.Interval.add (Block008.row_sound (2 : Fin 128)) (range280 z hz) (range1023 z hz)

theorem range1027 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1027 (u1027 z) :=
  Exact.Interval.mul (Block008.row_sound (3 : Fin 128)) (range1022 z hz) (range1026 z hz)

theorem range1028 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1028 (u1028 z) :=
  Exact.Interval.mul (Block008.row_sound (4 : Fin 128)) (range1024 z hz) (range1025 z hz)

theorem range1029 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1029 (u1029 z) :=
  Exact.Interval.neg (Block008.row_sound (5 : Fin 128)) (range1028 z hz)

theorem range1030 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1030 (u1030 z) :=
  Exact.Interval.add (Block008.row_sound (6 : Fin 128)) (range1027 z hz) (range1029 z hz)

theorem range1031 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1031 (u1031 z) :=
  Exact.Interval.add (Block008.row_sound (7 : Fin 128)) (range266 z hz) (range981 z hz)

theorem range1032 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1032 (u1032 z) :=
  Exact.Interval.neg (Block008.row_sound (8 : Fin 128)) (range280 z hz)

theorem range1033 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1033 (u1033 z) :=
  Exact.Interval.add (Block008.row_sound (9 : Fin 128)) (range289 z hz) (range1032 z hz)

theorem range1034 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1034 (u1034 z) :=
  Exact.Interval.add (Block008.row_sound (10 : Fin 128)) (range238 z hz) (range1032 z hz)

theorem range1035 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1035 (u1035 z) :=
  Exact.Interval.mul (Block008.row_sound (11 : Fin 128)) (range1031 z hz) (range1034 z hz)

theorem range1036 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1036 (u1036 z) :=
  Exact.Interval.mul (Block008.row_sound (12 : Fin 128)) (range1033 z hz) (range982 z hz)

theorem range1037 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1037 (u1037 z) :=
  Exact.Interval.neg (Block008.row_sound (13 : Fin 128)) (range1036 z hz)

theorem range1038 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1038 (u1038 z) :=
  Exact.Interval.add (Block008.row_sound (14 : Fin 128)) (range1035 z hz) (range1037 z hz)

theorem range1039 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1039 (u1039 z) :=
  Exact.Interval.add (Block008.row_sound (15 : Fin 128)) (range273 z hz) (range981 z hz)

theorem range1040 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1040 (u1040 z) :=
  Exact.Interval.add (Block008.row_sound (16 : Fin 128)) (range276 z hz) (range1032 z hz)

theorem range1041 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1041 (u1041 z) :=
  Exact.Interval.mul (Block008.row_sound (17 : Fin 128)) (range982 z hz) (range1040 z hz)

theorem range1042 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1042 (u1042 z) :=
  Exact.Interval.mul (Block008.row_sound (18 : Fin 128)) (range1034 z hz) (range1039 z hz)

theorem range1043 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1043 (u1043 z) :=
  Exact.Interval.neg (Block008.row_sound (19 : Fin 128)) (range1042 z hz)

theorem range1044 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1044 (u1044 z) :=
  Exact.Interval.add (Block008.row_sound (20 : Fin 128)) (range1041 z hz) (range1043 z hz)

theorem range1045 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1045 (u1045 z) :=
  Exact.Interval.mul (Block008.row_sound (21 : Fin 128)) (range1031 z hz) (range1040 z hz)

theorem range1046 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1046 (u1046 z) :=
  Exact.Interval.mul (Block008.row_sound (22 : Fin 128)) (range1033 z hz) (range1039 z hz)

theorem range1047 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1047 (u1047 z) :=
  Exact.Interval.neg (Block008.row_sound (23 : Fin 128)) (range1046 z hz)

theorem range1048 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1048 (u1048 z) :=
  Exact.Interval.add (Block008.row_sound (24 : Fin 128)) (range1045 z hz) (range1047 z hz)

theorem range1049 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1049 (u1049 z) :=
  Exact.Interval.add (Block008.row_sound (25 : Fin 128)) (range273 z hz) (range1021 z hz)

theorem range1050 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1050 (u1050 z) :=
  Exact.Interval.add (Block008.row_sound (26 : Fin 128)) (range276 z hz) (range1023 z hz)

theorem range1051 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1051 (u1051 z) :=
  Exact.Interval.mul (Block008.row_sound (27 : Fin 128)) (range1022 z hz) (range1050 z hz)

theorem range1052 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1052 (u1052 z) :=
  Exact.Interval.mul (Block008.row_sound (28 : Fin 128)) (range1024 z hz) (range1049 z hz)

theorem range1053 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1053 (u1053 z) :=
  Exact.Interval.neg (Block008.row_sound (29 : Fin 128)) (range1052 z hz)

theorem range1054 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1054 (u1054 z) :=
  Exact.Interval.add (Block008.row_sound (30 : Fin 128)) (range1051 z hz) (range1053 z hz)

theorem range1055 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1055 (u1055 z) :=
  Exact.Interval.neg (Block008.row_sound (31 : Fin 128)) (range273 z hz)

theorem range1056 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1056 (u1056 z) :=
  Exact.Interval.add (Block008.row_sound (32 : Fin 128)) (range266 z hz) (range1055 z hz)

theorem range1057 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1057 (u1057 z) :=
  Exact.Interval.neg (Block008.row_sound (33 : Fin 128)) (range276 z hz)

theorem range1058 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1058 (u1058 z) :=
  Exact.Interval.add (Block008.row_sound (34 : Fin 128)) (range289 z hz) (range1057 z hz)

theorem range1059 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1059 (u1059 z) :=
  Exact.Interval.add (Block008.row_sound (35 : Fin 128)) (range235 z hz) (range1055 z hz)

theorem range1060 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1060 (u1060 z) :=
  Exact.Interval.add (Block008.row_sound (36 : Fin 128)) (range238 z hz) (range1057 z hz)

theorem range1061 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1061 (u1061 z) :=
  Exact.Interval.mul (Block008.row_sound (37 : Fin 128)) (range1056 z hz) (range1060 z hz)

theorem range1062 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1062 (u1062 z) :=
  Exact.Interval.mul (Block008.row_sound (38 : Fin 128)) (range1058 z hz) (range1059 z hz)

theorem range1063 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1063 (u1063 z) :=
  Exact.Interval.neg (Block008.row_sound (39 : Fin 128)) (range1062 z hz)

theorem range1064 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1064 (u1064 z) :=
  Exact.Interval.add (Block008.row_sound (40 : Fin 128)) (range1061 z hz) (range1063 z hz)

theorem range1065 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1065 (u1065 z) :=
  Exact.Interval.add (Block008.row_sound (41 : Fin 128)) (range270 z hz) (range1057 z hz)

theorem range1066 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1066 (u1066 z) :=
  Exact.Interval.mul (Block008.row_sound (42 : Fin 128)) (range1059 z hz) (range1065 z hz)

theorem range1067 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1067 (u1067 z) :=
  Exact.Interval.mul (Block008.row_sound (43 : Fin 128)) (range1060 z hz) (range1056 z hz)

theorem range1068 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1068 (u1068 z) :=
  Exact.Interval.neg (Block008.row_sound (44 : Fin 128)) (range1067 z hz)

theorem range1069 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1069 (u1069 z) :=
  Exact.Interval.add (Block008.row_sound (45 : Fin 128)) (range1066 z hz) (range1068 z hz)

theorem range1070 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1070 (u1070 z) :=
  Exact.Interval.mul (Block008.row_sound (46 : Fin 128)) (range1056 z hz) (range1065 z hz)

theorem range1071 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1071 (u1071 z) :=
  Exact.Interval.mul (Block008.row_sound (47 : Fin 128)) (range1058 z hz) (range1056 z hz)

theorem range1072 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1072 (u1072 z) :=
  Exact.Interval.neg (Block008.row_sound (48 : Fin 128)) (range1071 z hz)

theorem range1073 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1073 (u1073 z) :=
  Exact.Interval.add (Block008.row_sound (49 : Fin 128)) (range1070 z hz) (range1072 z hz)

theorem range1074 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1074 (u1074 z) :=
  Exact.Interval.add (Block008.row_sound (50 : Fin 128)) (range266 z hz) (range1021 z hz)

theorem range1075 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1075 (u1075 z) :=
  Exact.Interval.add (Block008.row_sound (51 : Fin 128)) (range270 z hz) (range1023 z hz)

theorem range1076 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1076 (u1076 z) :=
  Exact.Interval.mul (Block008.row_sound (52 : Fin 128)) (range1022 z hz) (range1075 z hz)

theorem range1077 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1077 (u1077 z) :=
  Exact.Interval.mul (Block008.row_sound (53 : Fin 128)) (range1024 z hz) (range1074 z hz)

theorem range1078 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1078 (u1078 z) :=
  Exact.Interval.neg (Block008.row_sound (54 : Fin 128)) (range1077 z hz)

theorem range1079 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1079 (u1079 z) :=
  Exact.Interval.add (Block008.row_sound (55 : Fin 128)) (range1076 z hz) (range1078 z hz)

theorem range1080 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1080 (u1080 z) :=
  Exact.Interval.neg (Block008.row_sound (56 : Fin 128)) (range270 z hz)

theorem range1081 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1081 (u1081 z) :=
  Exact.Interval.add (Block008.row_sound (57 : Fin 128)) (range289 z hz) (range1080 z hz)

theorem range1082 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1082 (u1082 z) :=
  Exact.Interval.add (Block008.row_sound (58 : Fin 128)) (range238 z hz) (range1080 z hz)

theorem range1083 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1083 (u1083 z) :=
  Exact.Interval.mul (Block008.row_sound (59 : Fin 128)) (range1074 z hz) (range1082 z hz)

theorem range1084 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1084 (u1084 z) :=
  Exact.Interval.mul (Block008.row_sound (60 : Fin 128)) (range1081 z hz) (range1022 z hz)

theorem range1085 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1085 (u1085 z) :=
  Exact.Interval.neg (Block008.row_sound (61 : Fin 128)) (range1084 z hz)

theorem range1086 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1086 (u1086 z) :=
  Exact.Interval.add (Block008.row_sound (62 : Fin 128)) (range1083 z hz) (range1085 z hz)

theorem range1087 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1087 (u1087 z) :=
  Exact.Interval.add (Block008.row_sound (63 : Fin 128)) (range258 z hz) (range1021 z hz)

theorem range1088 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1088 (u1088 z) :=
  Exact.Interval.add (Block008.row_sound (64 : Fin 128)) (range262 z hz) (range1080 z hz)

theorem range1089 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1089 (u1089 z) :=
  Exact.Interval.mul (Block008.row_sound (65 : Fin 128)) (range1022 z hz) (range1088 z hz)

theorem range1090 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1090 (u1090 z) :=
  Exact.Interval.mul (Block008.row_sound (66 : Fin 128)) (range1082 z hz) (range1087 z hz)

theorem range1091 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1091 (u1091 z) :=
  Exact.Interval.neg (Block008.row_sound (67 : Fin 128)) (range1090 z hz)

theorem range1092 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1092 (u1092 z) :=
  Exact.Interval.add (Block008.row_sound (68 : Fin 128)) (range1089 z hz) (range1091 z hz)

theorem range1093 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1093 (u1093 z) :=
  Exact.Interval.mul (Block008.row_sound (69 : Fin 128)) (range1074 z hz) (range1088 z hz)

theorem range1094 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1094 (u1094 z) :=
  Exact.Interval.mul (Block008.row_sound (70 : Fin 128)) (range1081 z hz) (range1087 z hz)

theorem range1095 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1095 (u1095 z) :=
  Exact.Interval.neg (Block008.row_sound (71 : Fin 128)) (range1094 z hz)

theorem range1096 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1096 (u1096 z) :=
  Exact.Interval.add (Block008.row_sound (72 : Fin 128)) (range1093 z hz) (range1095 z hz)

theorem range1097 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1097 (u1097 z) :=
  Exact.Interval.add (Block008.row_sound (73 : Fin 128)) (range262 z hz) (range1023 z hz)

theorem range1098 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1098 (u1098 z) :=
  Exact.Interval.mul (Block008.row_sound (74 : Fin 128)) (range1022 z hz) (range1097 z hz)

theorem range1099 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1099 (u1099 z) :=
  Exact.Interval.mul (Block008.row_sound (75 : Fin 128)) (range1024 z hz) (range1087 z hz)

theorem range1100 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1100 (u1100 z) :=
  Exact.Interval.neg (Block008.row_sound (76 : Fin 128)) (range1099 z hz)

theorem range1101 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1101 (u1101 z) :=
  Exact.Interval.add (Block008.row_sound (77 : Fin 128)) (range1098 z hz) (range1100 z hz)

theorem range1102 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1102 (u1102 z) :=
  Exact.Interval.add (Block008.row_sound (78 : Fin 128)) (range290 z hz) (range1023 z hz)

theorem range1103 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1103 (u1103 z) :=
  Exact.Interval.mul (Block008.row_sound (79 : Fin 128)) (range1087 z hz) (range1024 z hz)

theorem range1104 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1104 (u1104 z) :=
  Exact.Interval.mul (Block008.row_sound (80 : Fin 128)) (range1102 z hz) (range1022 z hz)

theorem range1105 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1105 (u1105 z) :=
  Exact.Interval.neg (Block008.row_sound (81 : Fin 128)) (range1104 z hz)

theorem range1106 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1106 (u1106 z) :=
  Exact.Interval.add (Block008.row_sound (82 : Fin 128)) (range1103 z hz) (range1105 z hz)

theorem range1107 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1107 (u1107 z) :=
  Exact.Interval.mul (Block008.row_sound (83 : Fin 128)) (range1087 z hz) (range1097 z hz)

theorem range1108 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1108 (u1108 z) :=
  Exact.Interval.mul (Block008.row_sound (84 : Fin 128)) (range1102 z hz) (range1087 z hz)

theorem range1109 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1109 (u1109 z) :=
  Exact.Interval.neg (Block008.row_sound (85 : Fin 128)) (range1108 z hz)

theorem range1110 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1110 (u1110 z) :=
  Exact.Interval.add (Block008.row_sound (86 : Fin 128)) (range1107 z hz) (range1109 z hz)

theorem range1111 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1111 (u1111 z) :=
  Exact.Interval.neg (Block008.row_sound (87 : Fin 128)) (range258 z hz)

theorem range1112 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1112 (u1112 z) :=
  Exact.Interval.add (Block008.row_sound (88 : Fin 128)) (range235 z hz) (range1111 z hz)

theorem range1113 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1113 (u1113 z) :=
  Exact.Interval.neg (Block008.row_sound (89 : Fin 128)) (range290 z hz)

theorem range1114 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1114 (u1114 z) :=
  Exact.Interval.add (Block008.row_sound (90 : Fin 128)) (range238 z hz) (range1113 z hz)

theorem range1115 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1115 (u1115 z) :=
  Exact.Interval.add (Block008.row_sound (91 : Fin 128)) (range258 z hz) (range1111 z hz)

theorem range1116 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1116 (u1116 z) :=
  Exact.Interval.add (Block008.row_sound (92 : Fin 128)) (range262 z hz) (range1113 z hz)

theorem range1117 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1117 (u1117 z) :=
  Exact.Interval.mul (Block008.row_sound (93 : Fin 128)) (range1112 z hz) (range1116 z hz)

theorem range1118 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1118 (u1118 z) :=
  Exact.Interval.mul (Block008.row_sound (94 : Fin 128)) (range1114 z hz) (range1115 z hz)

theorem range1119 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1119 (u1119 z) :=
  Exact.Interval.neg (Block008.row_sound (95 : Fin 128)) (range1118 z hz)

theorem range1120 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1120 (u1120 z) :=
  Exact.Interval.add (Block008.row_sound (96 : Fin 128)) (range1117 z hz) (range1119 z hz)

theorem range1121 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1121 (u1121 z) :=
  Exact.Interval.add (Block008.row_sound (97 : Fin 128)) (range250 z hz) (range1111 z hz)

theorem range1122 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1122 (u1122 z) :=
  Exact.Interval.add (Block008.row_sound (98 : Fin 128)) (range292 z hz) (range1113 z hz)

theorem range1123 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1123 (u1123 z) :=
  Exact.Interval.mul (Block008.row_sound (99 : Fin 128)) (range1121 z hz) (range1114 z hz)

theorem range1124 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1124 (u1124 z) :=
  Exact.Interval.mul (Block008.row_sound (100 : Fin 128)) (range1122 z hz) (range1112 z hz)

theorem range1125 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1125 (u1125 z) :=
  Exact.Interval.neg (Block008.row_sound (101 : Fin 128)) (range1124 z hz)

theorem range1126 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1126 (u1126 z) :=
  Exact.Interval.add (Block008.row_sound (102 : Fin 128)) (range1123 z hz) (range1125 z hz)

theorem range1127 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1127 (u1127 z) :=
  Exact.Interval.mul (Block008.row_sound (103 : Fin 128)) (range1121 z hz) (range1116 z hz)

theorem range1128 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1128 (u1128 z) :=
  Exact.Interval.mul (Block008.row_sound (104 : Fin 128)) (range1122 z hz) (range1115 z hz)

theorem range1129 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1129 (u1129 z) :=
  Exact.Interval.neg (Block008.row_sound (105 : Fin 128)) (range1128 z hz)

theorem range1130 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1130 (u1130 z) :=
  Exact.Interval.add (Block008.row_sound (106 : Fin 128)) (range1127 z hz) (range1129 z hz)

theorem range1131 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1131 (u1131 z) :=
  Exact.Interval.neg (Block008.row_sound (107 : Fin 128)) (range250 z hz)

theorem range1132 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1132 (u1132 z) :=
  Exact.Interval.add (Block008.row_sound (108 : Fin 128)) (range235 z hz) (range1131 z hz)

theorem range1133 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1133 (u1133 z) :=
  Exact.Interval.neg (Block008.row_sound (109 : Fin 128)) (range292 z hz)

theorem range1134 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1134 (u1134 z) :=
  Exact.Interval.add (Block008.row_sound (110 : Fin 128)) (range238 z hz) (range1133 z hz)

theorem range1135 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1135 (u1135 z) :=
  Exact.Interval.add (Block008.row_sound (111 : Fin 128)) (range258 z hz) (range1131 z hz)

theorem range1136 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1136 (u1136 z) :=
  Exact.Interval.add (Block008.row_sound (112 : Fin 128)) (range262 z hz) (range1133 z hz)

theorem range1137 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1137 (u1137 z) :=
  Exact.Interval.mul (Block008.row_sound (113 : Fin 128)) (range1132 z hz) (range1136 z hz)

theorem range1138 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1138 (u1138 z) :=
  Exact.Interval.mul (Block008.row_sound (114 : Fin 128)) (range1134 z hz) (range1135 z hz)

theorem range1139 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1139 (u1139 z) :=
  Exact.Interval.neg (Block008.row_sound (115 : Fin 128)) (range1138 z hz)

theorem range1140 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1140 (u1140 z) :=
  Exact.Interval.add (Block008.row_sound (116 : Fin 128)) (range1137 z hz) (range1139 z hz)

theorem range1141 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1141 (u1141 z) :=
  Exact.Interval.add (Block008.row_sound (117 : Fin 128)) (range242 z hz) (range1131 z hz)

theorem range1142 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1142 (u1142 z) :=
  Exact.Interval.add (Block008.row_sound (118 : Fin 128)) (range294 z hz) (range1133 z hz)

theorem range1143 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1143 (u1143 z) :=
  Exact.Interval.mul (Block008.row_sound (119 : Fin 128)) (range1141 z hz) (range1134 z hz)

theorem range1144 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1144 (u1144 z) :=
  Exact.Interval.mul (Block008.row_sound (120 : Fin 128)) (range1142 z hz) (range1132 z hz)

theorem range1145 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1145 (u1145 z) :=
  Exact.Interval.neg (Block008.row_sound (121 : Fin 128)) (range1144 z hz)

theorem range1146 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1146 (u1146 z) :=
  Exact.Interval.add (Block008.row_sound (122 : Fin 128)) (range1143 z hz) (range1145 z hz)

theorem range1147 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1147 (u1147 z) :=
  Exact.Interval.mul (Block008.row_sound (123 : Fin 128)) (range1141 z hz) (range1136 z hz)

theorem range1148 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1148 (u1148 z) :=
  Exact.Interval.mul (Block008.row_sound (124 : Fin 128)) (range1142 z hz) (range1135 z hz)

theorem range1149 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1149 (u1149 z) :=
  Exact.Interval.neg (Block008.row_sound (125 : Fin 128)) (range1148 z hz)

theorem range1150 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1150 (u1150 z) :=
  Exact.Interval.add (Block008.row_sound (126 : Fin 128)) (range1147 z hz) (range1149 z hz)

theorem range1151 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1151 (u1151 z) :=
  Exact.Interval.neg (Block008.row_sound (127 : Fin 128)) (range242 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b1021 b1023 b1049 b1074 b1080 b1081 b1087 b1102 b1111 b1112 b1113 b1115 b1116 b1121 b1122 b1131 b1132 b1133 b1135 b1136 b1141 b1142 b1151 b1152 b1153 b1154 b1155 b1156 b1157 b1158 b1159 b1160 b1161 b1162 b1163 b1164 b1165 b1166 b1167 b1168 b1169 b1170 b1171 b1172 b1173 b1174 b1175 b1176 b1177 b1178 b1179 b1180 b1181 b1182 b1183 b1184 b1185 b1186 b1187 b1188 b1189 b1190 b1191 b1192 b1193 b1194 b1195 b1196 b1197 b1198 b1199 b1200 b1201 b1202 b1203 b1204 b1205 b1206 b1207 b1208 b1209 b1210 b1211 b1212 b1213 b1214 b1215 b1216 b1217 b1218 b1219 b1220 b1221 b1222 b1223 b1224 b1225 b1226 b1227 b1228 b1229 b1230 b1231 b1232 b1233 b1234 b1235 b1236 b1237 b1238 b1239 b1240 b1241 b1242 b1243 b1244 b1245 b1246 b1247 b1248 b1249 b1250 b1251 b1252 b1253 b1254 b1255 b1256 b1257 b1258 b1259 b1260 b1261 b1262 b1263 b1264 b1265 b1266 b1267 b1268 b1269 b1270 b1271 b1272 b1273 b1274 b1275 b1276 b1277 b1278 b1279 b189 b201 b235 b238 b242 b246 b254 b258 b262 b266 b270 b276 b289 b290 b294)
open DiskCovering.N27.Upper.Circuit (u1152 u1153 u1154 u1155 u1156 u1157 u1158 u1159 u1160 u1161 u1162 u1163 u1164 u1165 u1166 u1167 u1168 u1169 u1170 u1171 u1172 u1173 u1174 u1175 u1176 u1177 u1178 u1179 u1180 u1181 u1182 u1183 u1184 u1185 u1186 u1187 u1188 u1189 u1190 u1191 u1192 u1193 u1194 u1195 u1196 u1197 u1198 u1199 u1200 u1201 u1202 u1203 u1204 u1205 u1206 u1207 u1208 u1209 u1210 u1211 u1212 u1213 u1214 u1215 u1216 u1217 u1218 u1219 u1220 u1221 u1222 u1223 u1224 u1225 u1226 u1227 u1228 u1229 u1230 u1231 u1232 u1233 u1234 u1235 u1236 u1237 u1238 u1239 u1240 u1241 u1242 u1243 u1244 u1245 u1246 u1247 u1248 u1249 u1250 u1251 u1252 u1253 u1254 u1255 u1256 u1257 u1258 u1259 u1260 u1261 u1262 u1263 u1264 u1265 u1266 u1267 u1268 u1269 u1270 u1271 u1272 u1273 u1274 u1275 u1276 u1277 u1278 u1279)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block009

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add b235 b1151 b1152,
  .neg b294 b1153,
  .add b238 b1153 b1154,
  .add b258 b1151 b1155,
  .add b262 b1153 b1156,
  .mul b1152 b1156 b1157,
  .mul b1154 b1155 b1158,
  .neg b1158 b1159,
  .add b1157 b1159 b1160,
  .neg b254 b1161,
  .add b262 b1161 b1162,
  .add b238 b1161 b1163,
  .mul b1135 b1163 b1164,
  .mul b1162 b1132 b1165,
  .neg b1165 b1166,
  .add b1164 b1166 b1167,
  .add b246 b1161 b1168,
  .mul b1132 b1168 b1169,
  .mul b1163 b1141 b1170,
  .neg b1170 b1171,
  .add b1169 b1171 b1172,
  .mul b1135 b1168 b1173,
  .mul b1162 b1141 b1174,
  .neg b1174 b1175,
  .add b1173 b1175 b1176,
  .neg b262 b1177,
  .add b238 b1177 b1178,
  .add b242 b1111 b1179,
  .add b246 b1177 b1180,
  .mul b1112 b1180 b1181,
  .mul b1178 b1179 b1182,
  .neg b1182 b1183,
  .add b1181 b1183 b1184,
  .add b266 b1111 b1185,
  .add b289 b1177 b1186,
  .add b290 b1177 b1187,
  .mul b1185 b1187 b1188,
  .mul b1186 b1115 b1189,
  .neg b1189 b1190,
  .add b1188 b1190 b1191,
  .add b189 b1111 b1192,
  .add b201 b1177 b1193,
  .mul b1185 b1193 b1194,
  .mul b1186 b1192 b1195,
  .neg b1195 b1196,
  .add b1194 b1196 b1197,
  .add b189 b1021 b1198,
  .add b201 b1023 b1199,
  .mul b1087 b1199 b1200,
  .mul b1102 b1198 b1201,
  .neg b1201 b1202,
  .add b1200 b1202 b1203,
  .add b201 b1113 b1204,
  .mul b1115 b1204 b1205,
  .mul b1116 b1192 b1206,
  .neg b1206 b1207,
  .add b1205 b1207 b1208,
  .mul b1121 b1204 b1209,
  .mul b1122 b1192 b1210,
  .neg b1210 b1211,
  .add b1209 b1211 b1212,
  .add b189 b1131 b1213,
  .add b201 b1133 b1214,
  .mul b1135 b1214 b1215,
  .mul b1136 b1213 b1216,
  .neg b1216 b1217,
  .add b1215 b1217 b1218,
  .mul b1141 b1214 b1219,
  .mul b1142 b1213 b1220,
  .neg b1220 b1221,
  .add b1219 b1221 b1222,
  .add b189 b1151 b1223,
  .add b201 b1153 b1224,
  .mul b1155 b1224 b1225,
  .mul b1156 b1223 b1226,
  .neg b1226 b1227,
  .add b1225 b1227 b1228,
  .mul b1152 b1224 b1229,
  .mul b1154 b1223 b1230,
  .neg b1230 b1231,
  .add b1229 b1231 b1232,
  .neg b235 b1233,
  .add b258 b1233 b1234,
  .neg b238 b1235,
  .add b262 b1235 b1236,
  .add b189 b1233 b1237,
  .add b201 b1235 b1238,
  .mul b1234 b1238 b1239,
  .mul b1236 b1237 b1240,
  .neg b1240 b1241,
  .add b1239 b1241 b1242,
  .add b242 b1233 b1243,
  .add b246 b1235 b1244,
  .mul b1243 b1236 b1245,
  .mul b1244 b1234 b1246,
  .neg b1246 b1247,
  .add b1245 b1247 b1248,
  .mul b1243 b1238 b1249,
  .mul b1244 b1237 b1250,
  .neg b1250 b1251,
  .add b1249 b1251 b1252,
  .neg b246 b1253,
  .add b262 b1253 b1254,
  .add b201 b1253 b1255,
  .mul b1155 b1255 b1256,
  .mul b1254 b1223 b1257,
  .neg b1257 b1258,
  .add b1256 b1258 b1259,
  .add b270 b1177 b1260,
  .mul b1185 b1186 b1261,
  .mul b1260 b1185 b1262,
  .neg b1262 b1263,
  .add b1261 b1263 b1264,
  .mul b1260 b1192 b1265,
  .neg b1265 b1266,
  .add b1194 b1266 b1267,
  .add b201 b1080 b1268,
  .mul b1074 b1268 b1269,
  .mul b1081 b1198 b1270,
  .neg b1270 b1271,
  .add b1269 b1271 b1272,
  .add b276 b1080 b1273,
  .mul b1049 b1081 b1274,
  .mul b1273 b1074 b1275,
  .neg b1275 b1276,
  .add b1274 b1276 b1277,
  .mul b1049 b1268 b1278,
  .mul b1273 b1198 b1279]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block009

theorem range1152 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1152 (u1152 z) :=
  Exact.Interval.add (Block009.row_sound (0 : Fin 128)) (range235 z hz) (range1151 z hz)

theorem range1153 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1153 (u1153 z) :=
  Exact.Interval.neg (Block009.row_sound (1 : Fin 128)) (range294 z hz)

theorem range1154 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1154 (u1154 z) :=
  Exact.Interval.add (Block009.row_sound (2 : Fin 128)) (range238 z hz) (range1153 z hz)

theorem range1155 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1155 (u1155 z) :=
  Exact.Interval.add (Block009.row_sound (3 : Fin 128)) (range258 z hz) (range1151 z hz)

theorem range1156 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1156 (u1156 z) :=
  Exact.Interval.add (Block009.row_sound (4 : Fin 128)) (range262 z hz) (range1153 z hz)

theorem range1157 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1157 (u1157 z) :=
  Exact.Interval.mul (Block009.row_sound (5 : Fin 128)) (range1152 z hz) (range1156 z hz)

theorem range1158 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1158 (u1158 z) :=
  Exact.Interval.mul (Block009.row_sound (6 : Fin 128)) (range1154 z hz) (range1155 z hz)

theorem range1159 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1159 (u1159 z) :=
  Exact.Interval.neg (Block009.row_sound (7 : Fin 128)) (range1158 z hz)

theorem range1160 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1160 (u1160 z) :=
  Exact.Interval.add (Block009.row_sound (8 : Fin 128)) (range1157 z hz) (range1159 z hz)

theorem range1161 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1161 (u1161 z) :=
  Exact.Interval.neg (Block009.row_sound (9 : Fin 128)) (range254 z hz)

theorem range1162 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1162 (u1162 z) :=
  Exact.Interval.add (Block009.row_sound (10 : Fin 128)) (range262 z hz) (range1161 z hz)

theorem range1163 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1163 (u1163 z) :=
  Exact.Interval.add (Block009.row_sound (11 : Fin 128)) (range238 z hz) (range1161 z hz)

theorem range1164 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1164 (u1164 z) :=
  Exact.Interval.mul (Block009.row_sound (12 : Fin 128)) (range1135 z hz) (range1163 z hz)

theorem range1165 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1165 (u1165 z) :=
  Exact.Interval.mul (Block009.row_sound (13 : Fin 128)) (range1162 z hz) (range1132 z hz)

theorem range1166 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1166 (u1166 z) :=
  Exact.Interval.neg (Block009.row_sound (14 : Fin 128)) (range1165 z hz)

theorem range1167 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1167 (u1167 z) :=
  Exact.Interval.add (Block009.row_sound (15 : Fin 128)) (range1164 z hz) (range1166 z hz)

theorem range1168 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1168 (u1168 z) :=
  Exact.Interval.add (Block009.row_sound (16 : Fin 128)) (range246 z hz) (range1161 z hz)

theorem range1169 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1169 (u1169 z) :=
  Exact.Interval.mul (Block009.row_sound (17 : Fin 128)) (range1132 z hz) (range1168 z hz)

theorem range1170 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1170 (u1170 z) :=
  Exact.Interval.mul (Block009.row_sound (18 : Fin 128)) (range1163 z hz) (range1141 z hz)

theorem range1171 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1171 (u1171 z) :=
  Exact.Interval.neg (Block009.row_sound (19 : Fin 128)) (range1170 z hz)

theorem range1172 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1172 (u1172 z) :=
  Exact.Interval.add (Block009.row_sound (20 : Fin 128)) (range1169 z hz) (range1171 z hz)

theorem range1173 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1173 (u1173 z) :=
  Exact.Interval.mul (Block009.row_sound (21 : Fin 128)) (range1135 z hz) (range1168 z hz)

theorem range1174 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1174 (u1174 z) :=
  Exact.Interval.mul (Block009.row_sound (22 : Fin 128)) (range1162 z hz) (range1141 z hz)

theorem range1175 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1175 (u1175 z) :=
  Exact.Interval.neg (Block009.row_sound (23 : Fin 128)) (range1174 z hz)

theorem range1176 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1176 (u1176 z) :=
  Exact.Interval.add (Block009.row_sound (24 : Fin 128)) (range1173 z hz) (range1175 z hz)

theorem range1177 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1177 (u1177 z) :=
  Exact.Interval.neg (Block009.row_sound (25 : Fin 128)) (range262 z hz)

theorem range1178 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1178 (u1178 z) :=
  Exact.Interval.add (Block009.row_sound (26 : Fin 128)) (range238 z hz) (range1177 z hz)

theorem range1179 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1179 (u1179 z) :=
  Exact.Interval.add (Block009.row_sound (27 : Fin 128)) (range242 z hz) (range1111 z hz)

theorem range1180 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1180 (u1180 z) :=
  Exact.Interval.add (Block009.row_sound (28 : Fin 128)) (range246 z hz) (range1177 z hz)

theorem range1181 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1181 (u1181 z) :=
  Exact.Interval.mul (Block009.row_sound (29 : Fin 128)) (range1112 z hz) (range1180 z hz)

theorem range1182 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1182 (u1182 z) :=
  Exact.Interval.mul (Block009.row_sound (30 : Fin 128)) (range1178 z hz) (range1179 z hz)

theorem range1183 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1183 (u1183 z) :=
  Exact.Interval.neg (Block009.row_sound (31 : Fin 128)) (range1182 z hz)

theorem range1184 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1184 (u1184 z) :=
  Exact.Interval.add (Block009.row_sound (32 : Fin 128)) (range1181 z hz) (range1183 z hz)

theorem range1185 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1185 (u1185 z) :=
  Exact.Interval.add (Block009.row_sound (33 : Fin 128)) (range266 z hz) (range1111 z hz)

theorem range1186 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1186 (u1186 z) :=
  Exact.Interval.add (Block009.row_sound (34 : Fin 128)) (range289 z hz) (range1177 z hz)

theorem range1187 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1187 (u1187 z) :=
  Exact.Interval.add (Block009.row_sound (35 : Fin 128)) (range290 z hz) (range1177 z hz)

theorem range1188 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1188 (u1188 z) :=
  Exact.Interval.mul (Block009.row_sound (36 : Fin 128)) (range1185 z hz) (range1187 z hz)

theorem range1189 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1189 (u1189 z) :=
  Exact.Interval.mul (Block009.row_sound (37 : Fin 128)) (range1186 z hz) (range1115 z hz)

theorem range1190 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1190 (u1190 z) :=
  Exact.Interval.neg (Block009.row_sound (38 : Fin 128)) (range1189 z hz)

theorem range1191 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1191 (u1191 z) :=
  Exact.Interval.add (Block009.row_sound (39 : Fin 128)) (range1188 z hz) (range1190 z hz)

theorem range1192 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1192 (u1192 z) :=
  Exact.Interval.add (Block009.row_sound (40 : Fin 128)) (range189 z hz) (range1111 z hz)

theorem range1193 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1193 (u1193 z) :=
  Exact.Interval.add (Block009.row_sound (41 : Fin 128)) (range201 z hz) (range1177 z hz)

theorem range1194 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1194 (u1194 z) :=
  Exact.Interval.mul (Block009.row_sound (42 : Fin 128)) (range1185 z hz) (range1193 z hz)

theorem range1195 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1195 (u1195 z) :=
  Exact.Interval.mul (Block009.row_sound (43 : Fin 128)) (range1186 z hz) (range1192 z hz)

theorem range1196 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1196 (u1196 z) :=
  Exact.Interval.neg (Block009.row_sound (44 : Fin 128)) (range1195 z hz)

theorem range1197 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1197 (u1197 z) :=
  Exact.Interval.add (Block009.row_sound (45 : Fin 128)) (range1194 z hz) (range1196 z hz)

theorem range1198 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1198 (u1198 z) :=
  Exact.Interval.add (Block009.row_sound (46 : Fin 128)) (range189 z hz) (range1021 z hz)

theorem range1199 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1199 (u1199 z) :=
  Exact.Interval.add (Block009.row_sound (47 : Fin 128)) (range201 z hz) (range1023 z hz)

theorem range1200 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1200 (u1200 z) :=
  Exact.Interval.mul (Block009.row_sound (48 : Fin 128)) (range1087 z hz) (range1199 z hz)

theorem range1201 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1201 (u1201 z) :=
  Exact.Interval.mul (Block009.row_sound (49 : Fin 128)) (range1102 z hz) (range1198 z hz)

theorem range1202 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1202 (u1202 z) :=
  Exact.Interval.neg (Block009.row_sound (50 : Fin 128)) (range1201 z hz)

theorem range1203 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1203 (u1203 z) :=
  Exact.Interval.add (Block009.row_sound (51 : Fin 128)) (range1200 z hz) (range1202 z hz)

theorem range1204 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1204 (u1204 z) :=
  Exact.Interval.add (Block009.row_sound (52 : Fin 128)) (range201 z hz) (range1113 z hz)

theorem range1205 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1205 (u1205 z) :=
  Exact.Interval.mul (Block009.row_sound (53 : Fin 128)) (range1115 z hz) (range1204 z hz)

theorem range1206 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1206 (u1206 z) :=
  Exact.Interval.mul (Block009.row_sound (54 : Fin 128)) (range1116 z hz) (range1192 z hz)

theorem range1207 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1207 (u1207 z) :=
  Exact.Interval.neg (Block009.row_sound (55 : Fin 128)) (range1206 z hz)

theorem range1208 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1208 (u1208 z) :=
  Exact.Interval.add (Block009.row_sound (56 : Fin 128)) (range1205 z hz) (range1207 z hz)

theorem range1209 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1209 (u1209 z) :=
  Exact.Interval.mul (Block009.row_sound (57 : Fin 128)) (range1121 z hz) (range1204 z hz)

theorem range1210 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1210 (u1210 z) :=
  Exact.Interval.mul (Block009.row_sound (58 : Fin 128)) (range1122 z hz) (range1192 z hz)

theorem range1211 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1211 (u1211 z) :=
  Exact.Interval.neg (Block009.row_sound (59 : Fin 128)) (range1210 z hz)

theorem range1212 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1212 (u1212 z) :=
  Exact.Interval.add (Block009.row_sound (60 : Fin 128)) (range1209 z hz) (range1211 z hz)

theorem range1213 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1213 (u1213 z) :=
  Exact.Interval.add (Block009.row_sound (61 : Fin 128)) (range189 z hz) (range1131 z hz)

theorem range1214 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1214 (u1214 z) :=
  Exact.Interval.add (Block009.row_sound (62 : Fin 128)) (range201 z hz) (range1133 z hz)

theorem range1215 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1215 (u1215 z) :=
  Exact.Interval.mul (Block009.row_sound (63 : Fin 128)) (range1135 z hz) (range1214 z hz)

theorem range1216 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1216 (u1216 z) :=
  Exact.Interval.mul (Block009.row_sound (64 : Fin 128)) (range1136 z hz) (range1213 z hz)

theorem range1217 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1217 (u1217 z) :=
  Exact.Interval.neg (Block009.row_sound (65 : Fin 128)) (range1216 z hz)

theorem range1218 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1218 (u1218 z) :=
  Exact.Interval.add (Block009.row_sound (66 : Fin 128)) (range1215 z hz) (range1217 z hz)

theorem range1219 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1219 (u1219 z) :=
  Exact.Interval.mul (Block009.row_sound (67 : Fin 128)) (range1141 z hz) (range1214 z hz)

theorem range1220 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1220 (u1220 z) :=
  Exact.Interval.mul (Block009.row_sound (68 : Fin 128)) (range1142 z hz) (range1213 z hz)

theorem range1221 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1221 (u1221 z) :=
  Exact.Interval.neg (Block009.row_sound (69 : Fin 128)) (range1220 z hz)

theorem range1222 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1222 (u1222 z) :=
  Exact.Interval.add (Block009.row_sound (70 : Fin 128)) (range1219 z hz) (range1221 z hz)

theorem range1223 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1223 (u1223 z) :=
  Exact.Interval.add (Block009.row_sound (71 : Fin 128)) (range189 z hz) (range1151 z hz)

theorem range1224 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1224 (u1224 z) :=
  Exact.Interval.add (Block009.row_sound (72 : Fin 128)) (range201 z hz) (range1153 z hz)

theorem range1225 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1225 (u1225 z) :=
  Exact.Interval.mul (Block009.row_sound (73 : Fin 128)) (range1155 z hz) (range1224 z hz)

theorem range1226 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1226 (u1226 z) :=
  Exact.Interval.mul (Block009.row_sound (74 : Fin 128)) (range1156 z hz) (range1223 z hz)

theorem range1227 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1227 (u1227 z) :=
  Exact.Interval.neg (Block009.row_sound (75 : Fin 128)) (range1226 z hz)

theorem range1228 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1228 (u1228 z) :=
  Exact.Interval.add (Block009.row_sound (76 : Fin 128)) (range1225 z hz) (range1227 z hz)

theorem range1229 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1229 (u1229 z) :=
  Exact.Interval.mul (Block009.row_sound (77 : Fin 128)) (range1152 z hz) (range1224 z hz)

theorem range1230 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1230 (u1230 z) :=
  Exact.Interval.mul (Block009.row_sound (78 : Fin 128)) (range1154 z hz) (range1223 z hz)

theorem range1231 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1231 (u1231 z) :=
  Exact.Interval.neg (Block009.row_sound (79 : Fin 128)) (range1230 z hz)

theorem range1232 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1232 (u1232 z) :=
  Exact.Interval.add (Block009.row_sound (80 : Fin 128)) (range1229 z hz) (range1231 z hz)

theorem range1233 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1233 (u1233 z) :=
  Exact.Interval.neg (Block009.row_sound (81 : Fin 128)) (range235 z hz)

theorem range1234 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1234 (u1234 z) :=
  Exact.Interval.add (Block009.row_sound (82 : Fin 128)) (range258 z hz) (range1233 z hz)

theorem range1235 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1235 (u1235 z) :=
  Exact.Interval.neg (Block009.row_sound (83 : Fin 128)) (range238 z hz)

theorem range1236 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1236 (u1236 z) :=
  Exact.Interval.add (Block009.row_sound (84 : Fin 128)) (range262 z hz) (range1235 z hz)

theorem range1237 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1237 (u1237 z) :=
  Exact.Interval.add (Block009.row_sound (85 : Fin 128)) (range189 z hz) (range1233 z hz)

theorem range1238 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1238 (u1238 z) :=
  Exact.Interval.add (Block009.row_sound (86 : Fin 128)) (range201 z hz) (range1235 z hz)

theorem range1239 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1239 (u1239 z) :=
  Exact.Interval.mul (Block009.row_sound (87 : Fin 128)) (range1234 z hz) (range1238 z hz)

theorem range1240 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1240 (u1240 z) :=
  Exact.Interval.mul (Block009.row_sound (88 : Fin 128)) (range1236 z hz) (range1237 z hz)

theorem range1241 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1241 (u1241 z) :=
  Exact.Interval.neg (Block009.row_sound (89 : Fin 128)) (range1240 z hz)

theorem range1242 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1242 (u1242 z) :=
  Exact.Interval.add (Block009.row_sound (90 : Fin 128)) (range1239 z hz) (range1241 z hz)

theorem range1243 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1243 (u1243 z) :=
  Exact.Interval.add (Block009.row_sound (91 : Fin 128)) (range242 z hz) (range1233 z hz)

theorem range1244 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1244 (u1244 z) :=
  Exact.Interval.add (Block009.row_sound (92 : Fin 128)) (range246 z hz) (range1235 z hz)

theorem range1245 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1245 (u1245 z) :=
  Exact.Interval.mul (Block009.row_sound (93 : Fin 128)) (range1243 z hz) (range1236 z hz)

theorem range1246 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1246 (u1246 z) :=
  Exact.Interval.mul (Block009.row_sound (94 : Fin 128)) (range1244 z hz) (range1234 z hz)

theorem range1247 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1247 (u1247 z) :=
  Exact.Interval.neg (Block009.row_sound (95 : Fin 128)) (range1246 z hz)

theorem range1248 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1248 (u1248 z) :=
  Exact.Interval.add (Block009.row_sound (96 : Fin 128)) (range1245 z hz) (range1247 z hz)

theorem range1249 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1249 (u1249 z) :=
  Exact.Interval.mul (Block009.row_sound (97 : Fin 128)) (range1243 z hz) (range1238 z hz)

theorem range1250 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1250 (u1250 z) :=
  Exact.Interval.mul (Block009.row_sound (98 : Fin 128)) (range1244 z hz) (range1237 z hz)

theorem range1251 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1251 (u1251 z) :=
  Exact.Interval.neg (Block009.row_sound (99 : Fin 128)) (range1250 z hz)

theorem range1252 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1252 (u1252 z) :=
  Exact.Interval.add (Block009.row_sound (100 : Fin 128)) (range1249 z hz) (range1251 z hz)

theorem range1253 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1253 (u1253 z) :=
  Exact.Interval.neg (Block009.row_sound (101 : Fin 128)) (range246 z hz)

theorem range1254 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1254 (u1254 z) :=
  Exact.Interval.add (Block009.row_sound (102 : Fin 128)) (range262 z hz) (range1253 z hz)

theorem range1255 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1255 (u1255 z) :=
  Exact.Interval.add (Block009.row_sound (103 : Fin 128)) (range201 z hz) (range1253 z hz)

theorem range1256 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1256 (u1256 z) :=
  Exact.Interval.mul (Block009.row_sound (104 : Fin 128)) (range1155 z hz) (range1255 z hz)

theorem range1257 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1257 (u1257 z) :=
  Exact.Interval.mul (Block009.row_sound (105 : Fin 128)) (range1254 z hz) (range1223 z hz)

theorem range1258 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1258 (u1258 z) :=
  Exact.Interval.neg (Block009.row_sound (106 : Fin 128)) (range1257 z hz)

theorem range1259 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1259 (u1259 z) :=
  Exact.Interval.add (Block009.row_sound (107 : Fin 128)) (range1256 z hz) (range1258 z hz)

theorem range1260 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1260 (u1260 z) :=
  Exact.Interval.add (Block009.row_sound (108 : Fin 128)) (range270 z hz) (range1177 z hz)

theorem range1261 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1261 (u1261 z) :=
  Exact.Interval.mul (Block009.row_sound (109 : Fin 128)) (range1185 z hz) (range1186 z hz)

theorem range1262 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1262 (u1262 z) :=
  Exact.Interval.mul (Block009.row_sound (110 : Fin 128)) (range1260 z hz) (range1185 z hz)

theorem range1263 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1263 (u1263 z) :=
  Exact.Interval.neg (Block009.row_sound (111 : Fin 128)) (range1262 z hz)

theorem range1264 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1264 (u1264 z) :=
  Exact.Interval.add (Block009.row_sound (112 : Fin 128)) (range1261 z hz) (range1263 z hz)

theorem range1265 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1265 (u1265 z) :=
  Exact.Interval.mul (Block009.row_sound (113 : Fin 128)) (range1260 z hz) (range1192 z hz)

theorem range1266 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1266 (u1266 z) :=
  Exact.Interval.neg (Block009.row_sound (114 : Fin 128)) (range1265 z hz)

theorem range1267 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1267 (u1267 z) :=
  Exact.Interval.add (Block009.row_sound (115 : Fin 128)) (range1194 z hz) (range1266 z hz)

theorem range1268 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1268 (u1268 z) :=
  Exact.Interval.add (Block009.row_sound (116 : Fin 128)) (range201 z hz) (range1080 z hz)

theorem range1269 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1269 (u1269 z) :=
  Exact.Interval.mul (Block009.row_sound (117 : Fin 128)) (range1074 z hz) (range1268 z hz)

theorem range1270 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1270 (u1270 z) :=
  Exact.Interval.mul (Block009.row_sound (118 : Fin 128)) (range1081 z hz) (range1198 z hz)

theorem range1271 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1271 (u1271 z) :=
  Exact.Interval.neg (Block009.row_sound (119 : Fin 128)) (range1270 z hz)

theorem range1272 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1272 (u1272 z) :=
  Exact.Interval.add (Block009.row_sound (120 : Fin 128)) (range1269 z hz) (range1271 z hz)

theorem range1273 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1273 (u1273 z) :=
  Exact.Interval.add (Block009.row_sound (121 : Fin 128)) (range276 z hz) (range1080 z hz)

theorem range1274 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1274 (u1274 z) :=
  Exact.Interval.mul (Block009.row_sound (122 : Fin 128)) (range1049 z hz) (range1081 z hz)

theorem range1275 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1275 (u1275 z) :=
  Exact.Interval.mul (Block009.row_sound (123 : Fin 128)) (range1273 z hz) (range1074 z hz)

theorem range1276 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1276 (u1276 z) :=
  Exact.Interval.neg (Block009.row_sound (124 : Fin 128)) (range1275 z hz)

theorem range1277 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1277 (u1277 z) :=
  Exact.Interval.add (Block009.row_sound (125 : Fin 128)) (range1274 z hz) (range1276 z hz)

theorem range1278 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1278 (u1278 z) :=
  Exact.Interval.mul (Block009.row_sound (126 : Fin 128)) (range1049 z hz) (range1268 z hz)

theorem range1279 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1279 (u1279 z) :=
  Exact.Interval.mul (Block009.row_sound (127 : Fin 128)) (range1273 z hz) (range1198 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b1001 b1003 b1011 b1012 b1021 b1023 b1031 b1032 b1033 b1055 b1056 b1057 b1058 b1087 b1102 b1111 b1113 b1192 b1198 b1199 b1204 b1278 b1279 b1280 b1281 b1282 b1283 b1284 b1285 b1286 b1287 b1288 b1289 b1290 b1291 b1292 b1293 b1294 b1295 b1296 b1297 b1298 b1299 b1300 b1301 b1302 b1303 b1304 b1305 b1306 b1307 b1308 b1309 b1310 b1311 b1312 b1313 b1314 b1315 b1316 b1317 b1318 b1319 b1320 b1321 b1322 b1323 b1324 b1325 b1326 b1327 b1328 b1329 b1330 b1331 b1332 b1333 b1334 b1335 b1336 b1337 b1338 b1339 b1340 b1341 b1342 b1343 b1344 b1345 b1346 b1347 b1348 b1349 b1350 b1351 b1352 b1353 b1354 b1355 b1356 b1357 b1358 b1359 b1360 b1361 b1362 b1363 b1364 b1365 b1366 b1367 b1368 b1369 b1370 b1371 b1372 b1373 b1374 b1375 b1376 b1377 b1378 b1379 b1380 b1381 b1382 b1383 b1384 b1385 b1386 b1387 b1388 b1389 b1390 b1391 b1392 b1393 b1394 b1395 b1396 b1397 b1398 b1399 b1400 b1401 b1402 b1403 b1404 b1405 b1406 b1407 b189 b201 b214 b215 b266 b270 b273 b276 b278 b280 b282 b285 b286 b288 b289 b945 b955 b965 b972 b981 b983 b985 b991 b992)
open DiskCovering.N27.Upper.Circuit (u1280 u1281 u1282 u1283 u1284 u1285 u1286 u1287 u1288 u1289 u1290 u1291 u1292 u1293 u1294 u1295 u1296 u1297 u1298 u1299 u1300 u1301 u1302 u1303 u1304 u1305 u1306 u1307 u1308 u1309 u1310 u1311 u1312 u1313 u1314 u1315 u1316 u1317 u1318 u1319 u1320 u1321 u1322 u1323 u1324 u1325 u1326 u1327 u1328 u1329 u1330 u1331 u1332 u1333 u1334 u1335 u1336 u1337 u1338 u1339 u1340 u1341 u1342 u1343 u1344 u1345 u1346 u1347 u1348 u1349 u1350 u1351 u1352 u1353 u1354 u1355 u1356 u1357 u1358 u1359 u1360 u1361 u1362 u1363 u1364 u1365 u1366 u1367 u1368 u1369 u1370 u1371 u1372 u1373 u1374 u1375 u1376 u1377 u1378 u1379 u1380 u1381 u1382 u1383 u1384 u1385 u1386 u1387 u1388 u1389 u1390 u1391 u1392 u1393 u1394 u1395 u1396 u1397 u1398 u1399 u1400 u1401 u1402 u1403 u1404 u1405 u1406 u1407)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block010

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .neg b1279 b1280,
  .add b1278 b1280 b1281,
  .add b189 b1055 b1282,
  .add b201 b1057 b1283,
  .mul b1056 b1283 b1284,
  .mul b1058 b1282 b1285,
  .neg b1285 b1286,
  .add b1284 b1286 b1287,
  .add b278 b1055 b1288,
  .add b280 b1057 b1289,
  .mul b1288 b1058 b1290,
  .mul b1289 b1056 b1291,
  .neg b1291 b1292,
  .add b1290 b1292 b1293,
  .mul b1288 b1283 b1294,
  .mul b1289 b1282 b1295,
  .neg b1295 b1296,
  .add b1294 b1296 b1297,
  .add b189 b981 b1298,
  .add b201 b1032 b1299,
  .mul b1031 b1299 b1300,
  .mul b1033 b1298 b1301,
  .neg b1301 b1302,
  .add b1300 b1302 b1303,
  .neg b189 b1304,
  .add b278 b1304 b1305,
  .neg b201 b1306,
  .add b280 b1306 b1307,
  .add b266 b1304 b1308,
  .add b289 b1306 b1309,
  .mul b1305 b1309 b1310,
  .mul b1307 b1308 b1311,
  .neg b1311 b1312,
  .add b1310 b1312 b1313,
  .add b214 b1304 b1314,
  .add b215 b1306 b1315,
  .mul b1305 b1315 b1316,
  .mul b1307 b1314 b1317,
  .neg b1317 b1318,
  .add b1316 b1318 b1319,
  .add b214 b981 b1320,
  .add b215 b1032 b1321,
  .mul b1031 b1321 b1322,
  .mul b1033 b1320 b1323,
  .neg b1323 b1324,
  .add b1322 b1324 b1325,
  .add b214 b1021 b1326,
  .add b215 b1023 b1327,
  .mul b1198 b1327 b1328,
  .mul b1199 b1326 b1329,
  .neg b1329 b1330,
  .add b1328 b1330 b1331,
  .mul b1087 b1327 b1332,
  .mul b1102 b1326 b1333,
  .neg b1333 b1334,
  .add b1332 b1334 b1335,
  .add b214 b1111 b1336,
  .add b215 b1113 b1337,
  .mul b1192 b1337 b1338,
  .mul b1204 b1336 b1339,
  .neg b1339 b1340,
  .add b1338 b1340 b1341,
  .add b288 b1032 b1342,
  .mul b991 b1033 b1343,
  .mul b1342 b1031 b1344,
  .neg b1344 b1345,
  .add b1343 b1345 b1346,
  .mul b991 b1321 b1347,
  .mul b1342 b1320 b1348,
  .neg b1348 b1349,
  .add b1347 b1349 b1350,
  .add b214 b1001 b1351,
  .add b215 b1003 b1352,
  .mul b1011 b1352 b1353,
  .mul b1012 b1351 b1354,
  .neg b1354 b1355,
  .add b1353 b1355 b1356,
  .add b286 b1032 b1357,
  .mul b985 b1342 b1358,
  .mul b1357 b991 b1359,
  .neg b1359 b1360,
  .add b1358 b1360 b1361,
  .mul b985 b1321 b1362,
  .mul b1357 b1320 b1363,
  .neg b1363 b1364,
  .add b1362 b1364 b1365,
  .add b215 b983 b1366,
  .mul b991 b1366 b1367,
  .mul b992 b1320 b1368,
  .neg b1368 b1369,
  .add b1367 b1369 b1370,
  .add b282 b981 b1371,
  .add b285 b1032 b1372,
  .mul b1371 b1357 b1373,
  .mul b1372 b985 b1374,
  .neg b1374 b1375,
  .add b1373 b1375 b1376,
  .mul b1371 b1321 b1377,
  .mul b1372 b1320 b1378,
  .neg b1378 b1379,
  .add b1377 b1379 b1380,
  .add b214 b945 b1381,
  .add b215 b965 b1382,
  .mul b955 b1382 b1383,
  .mul b972 b1381 b1384,
  .neg b1384 b1385,
  .add b1383 b1385 b1386,
  .add b273 b1304 b1387,
  .add b276 b1306 b1388,
  .mul b1387 b1307 b1389,
  .mul b1388 b1305 b1390,
  .neg b1390 b1391,
  .add b1389 b1391 b1392,
  .mul b1387 b1315 b1393,
  .mul b1388 b1314 b1394,
  .neg b1394 b1395,
  .add b1393 b1395 b1396,
  .add b214 b1055 b1397,
  .add b215 b1057 b1398,
  .mul b1288 b1398 b1399,
  .mul b1289 b1397 b1400,
  .neg b1400 b1401,
  .add b1399 b1401 b1402,
  .add b270 b1306 b1403,
  .mul b1308 b1388 b1404,
  .mul b1403 b1387 b1405,
  .neg b1405 b1406,
  .add b1404 b1406 b1407]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block010

theorem range1280 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1280 (u1280 z) :=
  Exact.Interval.neg (Block010.row_sound (0 : Fin 128)) (range1279 z hz)

theorem range1281 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1281 (u1281 z) :=
  Exact.Interval.add (Block010.row_sound (1 : Fin 128)) (range1278 z hz) (range1280 z hz)

theorem range1282 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1282 (u1282 z) :=
  Exact.Interval.add (Block010.row_sound (2 : Fin 128)) (range189 z hz) (range1055 z hz)

theorem range1283 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1283 (u1283 z) :=
  Exact.Interval.add (Block010.row_sound (3 : Fin 128)) (range201 z hz) (range1057 z hz)

theorem range1284 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1284 (u1284 z) :=
  Exact.Interval.mul (Block010.row_sound (4 : Fin 128)) (range1056 z hz) (range1283 z hz)

theorem range1285 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1285 (u1285 z) :=
  Exact.Interval.mul (Block010.row_sound (5 : Fin 128)) (range1058 z hz) (range1282 z hz)

theorem range1286 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1286 (u1286 z) :=
  Exact.Interval.neg (Block010.row_sound (6 : Fin 128)) (range1285 z hz)

theorem range1287 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1287 (u1287 z) :=
  Exact.Interval.add (Block010.row_sound (7 : Fin 128)) (range1284 z hz) (range1286 z hz)

theorem range1288 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1288 (u1288 z) :=
  Exact.Interval.add (Block010.row_sound (8 : Fin 128)) (range278 z hz) (range1055 z hz)

theorem range1289 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1289 (u1289 z) :=
  Exact.Interval.add (Block010.row_sound (9 : Fin 128)) (range280 z hz) (range1057 z hz)

theorem range1290 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1290 (u1290 z) :=
  Exact.Interval.mul (Block010.row_sound (10 : Fin 128)) (range1288 z hz) (range1058 z hz)

theorem range1291 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1291 (u1291 z) :=
  Exact.Interval.mul (Block010.row_sound (11 : Fin 128)) (range1289 z hz) (range1056 z hz)

theorem range1292 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1292 (u1292 z) :=
  Exact.Interval.neg (Block010.row_sound (12 : Fin 128)) (range1291 z hz)

theorem range1293 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1293 (u1293 z) :=
  Exact.Interval.add (Block010.row_sound (13 : Fin 128)) (range1290 z hz) (range1292 z hz)

theorem range1294 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1294 (u1294 z) :=
  Exact.Interval.mul (Block010.row_sound (14 : Fin 128)) (range1288 z hz) (range1283 z hz)

theorem range1295 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1295 (u1295 z) :=
  Exact.Interval.mul (Block010.row_sound (15 : Fin 128)) (range1289 z hz) (range1282 z hz)

theorem range1296 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1296 (u1296 z) :=
  Exact.Interval.neg (Block010.row_sound (16 : Fin 128)) (range1295 z hz)

theorem range1297 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1297 (u1297 z) :=
  Exact.Interval.add (Block010.row_sound (17 : Fin 128)) (range1294 z hz) (range1296 z hz)

theorem range1298 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1298 (u1298 z) :=
  Exact.Interval.add (Block010.row_sound (18 : Fin 128)) (range189 z hz) (range981 z hz)

theorem range1299 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1299 (u1299 z) :=
  Exact.Interval.add (Block010.row_sound (19 : Fin 128)) (range201 z hz) (range1032 z hz)

theorem range1300 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1300 (u1300 z) :=
  Exact.Interval.mul (Block010.row_sound (20 : Fin 128)) (range1031 z hz) (range1299 z hz)

theorem range1301 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1301 (u1301 z) :=
  Exact.Interval.mul (Block010.row_sound (21 : Fin 128)) (range1033 z hz) (range1298 z hz)

theorem range1302 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1302 (u1302 z) :=
  Exact.Interval.neg (Block010.row_sound (22 : Fin 128)) (range1301 z hz)

theorem range1303 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1303 (u1303 z) :=
  Exact.Interval.add (Block010.row_sound (23 : Fin 128)) (range1300 z hz) (range1302 z hz)

theorem range1304 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1304 (u1304 z) :=
  Exact.Interval.neg (Block010.row_sound (24 : Fin 128)) (range189 z hz)

theorem range1305 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1305 (u1305 z) :=
  Exact.Interval.add (Block010.row_sound (25 : Fin 128)) (range278 z hz) (range1304 z hz)

theorem range1306 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1306 (u1306 z) :=
  Exact.Interval.neg (Block010.row_sound (26 : Fin 128)) (range201 z hz)

theorem range1307 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1307 (u1307 z) :=
  Exact.Interval.add (Block010.row_sound (27 : Fin 128)) (range280 z hz) (range1306 z hz)

theorem range1308 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1308 (u1308 z) :=
  Exact.Interval.add (Block010.row_sound (28 : Fin 128)) (range266 z hz) (range1304 z hz)

theorem range1309 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1309 (u1309 z) :=
  Exact.Interval.add (Block010.row_sound (29 : Fin 128)) (range289 z hz) (range1306 z hz)

theorem range1310 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1310 (u1310 z) :=
  Exact.Interval.mul (Block010.row_sound (30 : Fin 128)) (range1305 z hz) (range1309 z hz)

theorem range1311 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1311 (u1311 z) :=
  Exact.Interval.mul (Block010.row_sound (31 : Fin 128)) (range1307 z hz) (range1308 z hz)

theorem range1312 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1312 (u1312 z) :=
  Exact.Interval.neg (Block010.row_sound (32 : Fin 128)) (range1311 z hz)

theorem range1313 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1313 (u1313 z) :=
  Exact.Interval.add (Block010.row_sound (33 : Fin 128)) (range1310 z hz) (range1312 z hz)

theorem range1314 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1314 (u1314 z) :=
  Exact.Interval.add (Block010.row_sound (34 : Fin 128)) (range214 z hz) (range1304 z hz)

theorem range1315 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1315 (u1315 z) :=
  Exact.Interval.add (Block010.row_sound (35 : Fin 128)) (range215 z hz) (range1306 z hz)

theorem range1316 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1316 (u1316 z) :=
  Exact.Interval.mul (Block010.row_sound (36 : Fin 128)) (range1305 z hz) (range1315 z hz)

theorem range1317 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1317 (u1317 z) :=
  Exact.Interval.mul (Block010.row_sound (37 : Fin 128)) (range1307 z hz) (range1314 z hz)

theorem range1318 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1318 (u1318 z) :=
  Exact.Interval.neg (Block010.row_sound (38 : Fin 128)) (range1317 z hz)

theorem range1319 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1319 (u1319 z) :=
  Exact.Interval.add (Block010.row_sound (39 : Fin 128)) (range1316 z hz) (range1318 z hz)

theorem range1320 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1320 (u1320 z) :=
  Exact.Interval.add (Block010.row_sound (40 : Fin 128)) (range214 z hz) (range981 z hz)

theorem range1321 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1321 (u1321 z) :=
  Exact.Interval.add (Block010.row_sound (41 : Fin 128)) (range215 z hz) (range1032 z hz)

theorem range1322 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1322 (u1322 z) :=
  Exact.Interval.mul (Block010.row_sound (42 : Fin 128)) (range1031 z hz) (range1321 z hz)

theorem range1323 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1323 (u1323 z) :=
  Exact.Interval.mul (Block010.row_sound (43 : Fin 128)) (range1033 z hz) (range1320 z hz)

theorem range1324 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1324 (u1324 z) :=
  Exact.Interval.neg (Block010.row_sound (44 : Fin 128)) (range1323 z hz)

theorem range1325 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1325 (u1325 z) :=
  Exact.Interval.add (Block010.row_sound (45 : Fin 128)) (range1322 z hz) (range1324 z hz)

theorem range1326 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1326 (u1326 z) :=
  Exact.Interval.add (Block010.row_sound (46 : Fin 128)) (range214 z hz) (range1021 z hz)

theorem range1327 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1327 (u1327 z) :=
  Exact.Interval.add (Block010.row_sound (47 : Fin 128)) (range215 z hz) (range1023 z hz)

theorem range1328 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1328 (u1328 z) :=
  Exact.Interval.mul (Block010.row_sound (48 : Fin 128)) (range1198 z hz) (range1327 z hz)

theorem range1329 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1329 (u1329 z) :=
  Exact.Interval.mul (Block010.row_sound (49 : Fin 128)) (range1199 z hz) (range1326 z hz)

theorem range1330 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1330 (u1330 z) :=
  Exact.Interval.neg (Block010.row_sound (50 : Fin 128)) (range1329 z hz)

theorem range1331 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1331 (u1331 z) :=
  Exact.Interval.add (Block010.row_sound (51 : Fin 128)) (range1328 z hz) (range1330 z hz)

theorem range1332 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1332 (u1332 z) :=
  Exact.Interval.mul (Block010.row_sound (52 : Fin 128)) (range1087 z hz) (range1327 z hz)

theorem range1333 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1333 (u1333 z) :=
  Exact.Interval.mul (Block010.row_sound (53 : Fin 128)) (range1102 z hz) (range1326 z hz)

theorem range1334 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1334 (u1334 z) :=
  Exact.Interval.neg (Block010.row_sound (54 : Fin 128)) (range1333 z hz)

theorem range1335 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1335 (u1335 z) :=
  Exact.Interval.add (Block010.row_sound (55 : Fin 128)) (range1332 z hz) (range1334 z hz)

theorem range1336 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1336 (u1336 z) :=
  Exact.Interval.add (Block010.row_sound (56 : Fin 128)) (range214 z hz) (range1111 z hz)

theorem range1337 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1337 (u1337 z) :=
  Exact.Interval.add (Block010.row_sound (57 : Fin 128)) (range215 z hz) (range1113 z hz)

theorem range1338 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1338 (u1338 z) :=
  Exact.Interval.mul (Block010.row_sound (58 : Fin 128)) (range1192 z hz) (range1337 z hz)

theorem range1339 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1339 (u1339 z) :=
  Exact.Interval.mul (Block010.row_sound (59 : Fin 128)) (range1204 z hz) (range1336 z hz)

theorem range1340 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1340 (u1340 z) :=
  Exact.Interval.neg (Block010.row_sound (60 : Fin 128)) (range1339 z hz)

theorem range1341 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1341 (u1341 z) :=
  Exact.Interval.add (Block010.row_sound (61 : Fin 128)) (range1338 z hz) (range1340 z hz)

theorem range1342 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1342 (u1342 z) :=
  Exact.Interval.add (Block010.row_sound (62 : Fin 128)) (range288 z hz) (range1032 z hz)

theorem range1343 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1343 (u1343 z) :=
  Exact.Interval.mul (Block010.row_sound (63 : Fin 128)) (range991 z hz) (range1033 z hz)

theorem range1344 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1344 (u1344 z) :=
  Exact.Interval.mul (Block010.row_sound (64 : Fin 128)) (range1342 z hz) (range1031 z hz)

theorem range1345 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1345 (u1345 z) :=
  Exact.Interval.neg (Block010.row_sound (65 : Fin 128)) (range1344 z hz)

theorem range1346 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1346 (u1346 z) :=
  Exact.Interval.add (Block010.row_sound (66 : Fin 128)) (range1343 z hz) (range1345 z hz)

theorem range1347 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1347 (u1347 z) :=
  Exact.Interval.mul (Block010.row_sound (67 : Fin 128)) (range991 z hz) (range1321 z hz)

theorem range1348 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1348 (u1348 z) :=
  Exact.Interval.mul (Block010.row_sound (68 : Fin 128)) (range1342 z hz) (range1320 z hz)

theorem range1349 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1349 (u1349 z) :=
  Exact.Interval.neg (Block010.row_sound (69 : Fin 128)) (range1348 z hz)

theorem range1350 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1350 (u1350 z) :=
  Exact.Interval.add (Block010.row_sound (70 : Fin 128)) (range1347 z hz) (range1349 z hz)

theorem range1351 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1351 (u1351 z) :=
  Exact.Interval.add (Block010.row_sound (71 : Fin 128)) (range214 z hz) (range1001 z hz)

theorem range1352 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1352 (u1352 z) :=
  Exact.Interval.add (Block010.row_sound (72 : Fin 128)) (range215 z hz) (range1003 z hz)

theorem range1353 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1353 (u1353 z) :=
  Exact.Interval.mul (Block010.row_sound (73 : Fin 128)) (range1011 z hz) (range1352 z hz)

theorem range1354 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1354 (u1354 z) :=
  Exact.Interval.mul (Block010.row_sound (74 : Fin 128)) (range1012 z hz) (range1351 z hz)

theorem range1355 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1355 (u1355 z) :=
  Exact.Interval.neg (Block010.row_sound (75 : Fin 128)) (range1354 z hz)

theorem range1356 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1356 (u1356 z) :=
  Exact.Interval.add (Block010.row_sound (76 : Fin 128)) (range1353 z hz) (range1355 z hz)

theorem range1357 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1357 (u1357 z) :=
  Exact.Interval.add (Block010.row_sound (77 : Fin 128)) (range286 z hz) (range1032 z hz)

theorem range1358 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1358 (u1358 z) :=
  Exact.Interval.mul (Block010.row_sound (78 : Fin 128)) (range985 z hz) (range1342 z hz)

theorem range1359 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1359 (u1359 z) :=
  Exact.Interval.mul (Block010.row_sound (79 : Fin 128)) (range1357 z hz) (range991 z hz)

theorem range1360 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1360 (u1360 z) :=
  Exact.Interval.neg (Block010.row_sound (80 : Fin 128)) (range1359 z hz)

theorem range1361 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1361 (u1361 z) :=
  Exact.Interval.add (Block010.row_sound (81 : Fin 128)) (range1358 z hz) (range1360 z hz)

theorem range1362 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1362 (u1362 z) :=
  Exact.Interval.mul (Block010.row_sound (82 : Fin 128)) (range985 z hz) (range1321 z hz)

theorem range1363 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1363 (u1363 z) :=
  Exact.Interval.mul (Block010.row_sound (83 : Fin 128)) (range1357 z hz) (range1320 z hz)

theorem range1364 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1364 (u1364 z) :=
  Exact.Interval.neg (Block010.row_sound (84 : Fin 128)) (range1363 z hz)

theorem range1365 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1365 (u1365 z) :=
  Exact.Interval.add (Block010.row_sound (85 : Fin 128)) (range1362 z hz) (range1364 z hz)

theorem range1366 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1366 (u1366 z) :=
  Exact.Interval.add (Block010.row_sound (86 : Fin 128)) (range215 z hz) (range983 z hz)

theorem range1367 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1367 (u1367 z) :=
  Exact.Interval.mul (Block010.row_sound (87 : Fin 128)) (range991 z hz) (range1366 z hz)

theorem range1368 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1368 (u1368 z) :=
  Exact.Interval.mul (Block010.row_sound (88 : Fin 128)) (range992 z hz) (range1320 z hz)

theorem range1369 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1369 (u1369 z) :=
  Exact.Interval.neg (Block010.row_sound (89 : Fin 128)) (range1368 z hz)

theorem range1370 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1370 (u1370 z) :=
  Exact.Interval.add (Block010.row_sound (90 : Fin 128)) (range1367 z hz) (range1369 z hz)

theorem range1371 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1371 (u1371 z) :=
  Exact.Interval.add (Block010.row_sound (91 : Fin 128)) (range282 z hz) (range981 z hz)

theorem range1372 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1372 (u1372 z) :=
  Exact.Interval.add (Block010.row_sound (92 : Fin 128)) (range285 z hz) (range1032 z hz)

theorem range1373 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1373 (u1373 z) :=
  Exact.Interval.mul (Block010.row_sound (93 : Fin 128)) (range1371 z hz) (range1357 z hz)

theorem range1374 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1374 (u1374 z) :=
  Exact.Interval.mul (Block010.row_sound (94 : Fin 128)) (range1372 z hz) (range985 z hz)

theorem range1375 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1375 (u1375 z) :=
  Exact.Interval.neg (Block010.row_sound (95 : Fin 128)) (range1374 z hz)

theorem range1376 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1376 (u1376 z) :=
  Exact.Interval.add (Block010.row_sound (96 : Fin 128)) (range1373 z hz) (range1375 z hz)

theorem range1377 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1377 (u1377 z) :=
  Exact.Interval.mul (Block010.row_sound (97 : Fin 128)) (range1371 z hz) (range1321 z hz)

theorem range1378 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1378 (u1378 z) :=
  Exact.Interval.mul (Block010.row_sound (98 : Fin 128)) (range1372 z hz) (range1320 z hz)

theorem range1379 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1379 (u1379 z) :=
  Exact.Interval.neg (Block010.row_sound (99 : Fin 128)) (range1378 z hz)

theorem range1380 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1380 (u1380 z) :=
  Exact.Interval.add (Block010.row_sound (100 : Fin 128)) (range1377 z hz) (range1379 z hz)

theorem range1381 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1381 (u1381 z) :=
  Exact.Interval.add (Block010.row_sound (101 : Fin 128)) (range214 z hz) (range945 z hz)

theorem range1382 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1382 (u1382 z) :=
  Exact.Interval.add (Block010.row_sound (102 : Fin 128)) (range215 z hz) (range965 z hz)

theorem range1383 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1383 (u1383 z) :=
  Exact.Interval.mul (Block010.row_sound (103 : Fin 128)) (range955 z hz) (range1382 z hz)

theorem range1384 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1384 (u1384 z) :=
  Exact.Interval.mul (Block010.row_sound (104 : Fin 128)) (range972 z hz) (range1381 z hz)

theorem range1385 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1385 (u1385 z) :=
  Exact.Interval.neg (Block010.row_sound (105 : Fin 128)) (range1384 z hz)

theorem range1386 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1386 (u1386 z) :=
  Exact.Interval.add (Block010.row_sound (106 : Fin 128)) (range1383 z hz) (range1385 z hz)

theorem range1387 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1387 (u1387 z) :=
  Exact.Interval.add (Block010.row_sound (107 : Fin 128)) (range273 z hz) (range1304 z hz)

theorem range1388 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1388 (u1388 z) :=
  Exact.Interval.add (Block010.row_sound (108 : Fin 128)) (range276 z hz) (range1306 z hz)

theorem range1389 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1389 (u1389 z) :=
  Exact.Interval.mul (Block010.row_sound (109 : Fin 128)) (range1387 z hz) (range1307 z hz)

theorem range1390 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1390 (u1390 z) :=
  Exact.Interval.mul (Block010.row_sound (110 : Fin 128)) (range1388 z hz) (range1305 z hz)

theorem range1391 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1391 (u1391 z) :=
  Exact.Interval.neg (Block010.row_sound (111 : Fin 128)) (range1390 z hz)

theorem range1392 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1392 (u1392 z) :=
  Exact.Interval.add (Block010.row_sound (112 : Fin 128)) (range1389 z hz) (range1391 z hz)

theorem range1393 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1393 (u1393 z) :=
  Exact.Interval.mul (Block010.row_sound (113 : Fin 128)) (range1387 z hz) (range1315 z hz)

theorem range1394 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1394 (u1394 z) :=
  Exact.Interval.mul (Block010.row_sound (114 : Fin 128)) (range1388 z hz) (range1314 z hz)

theorem range1395 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1395 (u1395 z) :=
  Exact.Interval.neg (Block010.row_sound (115 : Fin 128)) (range1394 z hz)

theorem range1396 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1396 (u1396 z) :=
  Exact.Interval.add (Block010.row_sound (116 : Fin 128)) (range1393 z hz) (range1395 z hz)

theorem range1397 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1397 (u1397 z) :=
  Exact.Interval.add (Block010.row_sound (117 : Fin 128)) (range214 z hz) (range1055 z hz)

theorem range1398 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1398 (u1398 z) :=
  Exact.Interval.add (Block010.row_sound (118 : Fin 128)) (range215 z hz) (range1057 z hz)

theorem range1399 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1399 (u1399 z) :=
  Exact.Interval.mul (Block010.row_sound (119 : Fin 128)) (range1288 z hz) (range1398 z hz)

theorem range1400 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1400 (u1400 z) :=
  Exact.Interval.mul (Block010.row_sound (120 : Fin 128)) (range1289 z hz) (range1397 z hz)

theorem range1401 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1401 (u1401 z) :=
  Exact.Interval.neg (Block010.row_sound (121 : Fin 128)) (range1400 z hz)

theorem range1402 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1402 (u1402 z) :=
  Exact.Interval.add (Block010.row_sound (122 : Fin 128)) (range1399 z hz) (range1401 z hz)

theorem range1403 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1403 (u1403 z) :=
  Exact.Interval.add (Block010.row_sound (123 : Fin 128)) (range270 z hz) (range1306 z hz)

theorem range1404 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1404 (u1404 z) :=
  Exact.Interval.mul (Block010.row_sound (124 : Fin 128)) (range1308 z hz) (range1388 z hz)

theorem range1405 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1405 (u1405 z) :=
  Exact.Interval.mul (Block010.row_sound (125 : Fin 128)) (range1403 z hz) (range1387 z hz)

theorem range1406 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1406 (u1406 z) :=
  Exact.Interval.neg (Block010.row_sound (126 : Fin 128)) (range1405 z hz)

theorem range1407 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1407 (u1407 z) :=
  Exact.Interval.add (Block010.row_sound (127 : Fin 128)) (range1404 z hz) (range1406 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b1001 b1003 b1011 b1012 b1021 b1023 b1032 b1049 b1055 b1057 b1080 b1273 b1288 b1289 b1308 b1314 b1315 b1320 b1321 b1326 b1327 b1351 b1352 b1366 b1371 b1372 b1381 b1382 b1403 b1408 b1409 b1410 b1411 b1412 b1413 b1414 b1415 b1416 b1417 b1418 b1419 b1420 b1421 b1422 b1423 b1424 b1425 b1426 b1427 b1428 b1429 b1430 b1431 b1432 b1433 b1434 b1435 b1436 b1437 b1438 b1439 b1440 b1441 b1442 b1443 b1444 b1445 b1446 b1447 b1448 b1449 b1450 b1451 b1452 b1453 b1454 b1455 b1456 b1457 b1458 b1459 b1460 b1461 b1462 b1463 b1464 b1465 b1466 b1467 b1468 b1469 b1470 b1471 b1472 b1473 b1474 b1475 b1476 b1477 b1478 b1479 b1480 b1481 b1482 b1483 b1484 b1485 b1486 b1487 b1488 b1489 b1490 b1491 b1492 b1493 b1494 b1495 b1496 b1497 b1498 b1499 b1500 b1501 b1502 b1503 b1504 b1505 b1506 b1507 b1508 b1509 b1510 b1511 b1512 b1513 b1514 b1515 b1516 b1517 b1518 b1519 b1520 b1521 b1522 b1523 b1524 b1525 b1526 b1527 b1528 b1529 b1530 b1531 b1532 b1533 b1534 b1535 b195 b196 b200 b214 b215 b273 b276 b278 b280 b282 b284 b285 b945 b946 b947 b948 b955 b965 b972 b981 b983 b991 b992)
open DiskCovering.N27.Upper.Circuit (u1408 u1409 u1410 u1411 u1412 u1413 u1414 u1415 u1416 u1417 u1418 u1419 u1420 u1421 u1422 u1423 u1424 u1425 u1426 u1427 u1428 u1429 u1430 u1431 u1432 u1433 u1434 u1435 u1436 u1437 u1438 u1439 u1440 u1441 u1442 u1443 u1444 u1445 u1446 u1447 u1448 u1449 u1450 u1451 u1452 u1453 u1454 u1455 u1456 u1457 u1458 u1459 u1460 u1461 u1462 u1463 u1464 u1465 u1466 u1467 u1468 u1469 u1470 u1471 u1472 u1473 u1474 u1475 u1476 u1477 u1478 u1479 u1480 u1481 u1482 u1483 u1484 u1485 u1486 u1487 u1488 u1489 u1490 u1491 u1492 u1493 u1494 u1495 u1496 u1497 u1498 u1499 u1500 u1501 u1502 u1503 u1504 u1505 u1506 u1507 u1508 u1509 u1510 u1511 u1512 u1513 u1514 u1515 u1516 u1517 u1518 u1519 u1520 u1521 u1522 u1523 u1524 u1525 u1526 u1527 u1528 u1529 u1530 u1531 u1532 u1533 u1534 u1535)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block011

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul b1308 b1315 b1408,
  .mul b1403 b1314 b1409,
  .neg b1409 b1410,
  .add b1408 b1410 b1411,
  .add b215 b1080 b1412,
  .mul b1049 b1412 b1413,
  .mul b1273 b1326 b1414,
  .neg b1414 b1415,
  .add b1413 b1415 b1416,
  .neg b214 b1417,
  .add b278 b1417 b1418,
  .neg b215 b1419,
  .add b280 b1419 b1420,
  .add b282 b1417 b1421,
  .add b285 b1419 b1422,
  .mul b1418 b1422 b1423,
  .mul b1420 b1421 b1424,
  .neg b1424 b1425,
  .add b1423 b1425 b1426,
  .add b195 b1417 b1427,
  .add b196 b1419 b1428,
  .mul b1418 b1428 b1429,
  .mul b1420 b1427 b1430,
  .neg b1430 b1431,
  .add b1429 b1431 b1432,
  .add b195 b981 b1433,
  .add b196 b1032 b1434,
  .mul b1371 b1434 b1435,
  .mul b1372 b1433 b1436,
  .neg b1436 b1437,
  .add b1435 b1437 b1438,
  .add b195 b945 b1439,
  .add b196 b965 b1440,
  .mul b1381 b1440 b1441,
  .mul b1382 b1439 b1442,
  .neg b1442 b1443,
  .add b1441 b1443 b1444,
  .add b284 b1032 b1445,
  .mul b1371 b1372 b1446,
  .mul b1445 b1371 b1447,
  .neg b1447 b1448,
  .add b1446 b1448 b1449,
  .mul b1445 b1433 b1450,
  .neg b1450 b1451,
  .add b1435 b1451 b1452,
  .add b196 b947 b1453,
  .mul b946 b1453 b1454,
  .mul b948 b1439 b1455,
  .neg b1455 b1456,
  .add b1454 b1456 b1457,
  .mul b955 b1440 b1458,
  .mul b972 b1439 b1459,
  .neg b1459 b1460,
  .add b1458 b1460 b1461,
  .add b196 b983 b1462,
  .mul b1320 b1462 b1463,
  .mul b1366 b1433 b1464,
  .neg b1464 b1465,
  .add b1463 b1465 b1466,
  .mul b991 b1462 b1467,
  .mul b992 b1433 b1468,
  .neg b1468 b1469,
  .add b1467 b1469 b1470,
  .add b195 b1001 b1471,
  .add b196 b1003 b1472,
  .mul b1351 b1472 b1473,
  .mul b1352 b1471 b1474,
  .neg b1474 b1475,
  .add b1473 b1475 b1476,
  .mul b1011 b1472 b1477,
  .mul b1012 b1471 b1478,
  .neg b1478 b1479,
  .add b1477 b1479 b1480,
  .add b195 b1021 b1481,
  .add b196 b1023 b1482,
  .mul b1326 b1482 b1483,
  .mul b1327 b1481 b1484,
  .neg b1484 b1485,
  .add b1483 b1485 b1486,
  .add b273 b1417 b1487,
  .add b276 b1419 b1488,
  .mul b1487 b1420 b1489,
  .mul b1488 b1418 b1490,
  .neg b1490 b1491,
  .add b1489 b1491 b1492,
  .add b200 b1419 b1493,
  .mul b1487 b1493 b1494,
  .mul b1488 b1427 b1495,
  .neg b1495 b1496,
  .add b1494 b1496 b1497,
  .add b195 b1055 b1498,
  .add b200 b1057 b1499,
  .mul b1288 b1499 b1500,
  .mul b1289 b1498 b1501,
  .neg b1501 b1502,
  .add b1500 b1502 b1503,
  .add b200 b1032 b1504,
  .mul b1320 b1504 b1505,
  .mul b1321 b1433 b1506,
  .neg b1506 b1507,
  .add b1505 b1507 b1508,
  .mul b1433 b1321 b1509,
  .mul b1434 b1320 b1510,
  .neg b1510 b1511,
  .add b1509 b1511 b1512,
  .mul b1433 b1504 b1513,
  .mul b1434 b1433 b1514,
  .neg b1514 b1515,
  .add b1513 b1515 b1516,
  .neg b195 b1517,
  .add b214 b1517 b1518,
  .neg b196 b1519,
  .add b215 b1519 b1520,
  .add b195 b1517 b1521,
  .add b200 b1519 b1522,
  .mul b1518 b1522 b1523,
  .mul b1520 b1521 b1524,
  .neg b1524 b1525,
  .add b1523 b1525 b1526,
  .mul b1371 b1504 b1527,
  .add b1527 b1451 b1528,
  .add b200 b947 b1529,
  .mul b1439 b1529 b1530,
  .mul b1453 b1439 b1531,
  .neg b1531 b1532,
  .add b1530 b1532 b1533,
  .mul b946 b1529 b1534,
  .add b1534 b1456 b1535]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block011

theorem range1408 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1408 (u1408 z) :=
  Exact.Interval.mul (Block011.row_sound (0 : Fin 128)) (range1308 z hz) (range1315 z hz)

theorem range1409 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1409 (u1409 z) :=
  Exact.Interval.mul (Block011.row_sound (1 : Fin 128)) (range1403 z hz) (range1314 z hz)

theorem range1410 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1410 (u1410 z) :=
  Exact.Interval.neg (Block011.row_sound (2 : Fin 128)) (range1409 z hz)

theorem range1411 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1411 (u1411 z) :=
  Exact.Interval.add (Block011.row_sound (3 : Fin 128)) (range1408 z hz) (range1410 z hz)

theorem range1412 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1412 (u1412 z) :=
  Exact.Interval.add (Block011.row_sound (4 : Fin 128)) (range215 z hz) (range1080 z hz)

theorem range1413 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1413 (u1413 z) :=
  Exact.Interval.mul (Block011.row_sound (5 : Fin 128)) (range1049 z hz) (range1412 z hz)

theorem range1414 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1414 (u1414 z) :=
  Exact.Interval.mul (Block011.row_sound (6 : Fin 128)) (range1273 z hz) (range1326 z hz)

theorem range1415 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1415 (u1415 z) :=
  Exact.Interval.neg (Block011.row_sound (7 : Fin 128)) (range1414 z hz)

theorem range1416 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1416 (u1416 z) :=
  Exact.Interval.add (Block011.row_sound (8 : Fin 128)) (range1413 z hz) (range1415 z hz)

theorem range1417 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1417 (u1417 z) :=
  Exact.Interval.neg (Block011.row_sound (9 : Fin 128)) (range214 z hz)

theorem range1418 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1418 (u1418 z) :=
  Exact.Interval.add (Block011.row_sound (10 : Fin 128)) (range278 z hz) (range1417 z hz)

theorem range1419 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1419 (u1419 z) :=
  Exact.Interval.neg (Block011.row_sound (11 : Fin 128)) (range215 z hz)

theorem range1420 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1420 (u1420 z) :=
  Exact.Interval.add (Block011.row_sound (12 : Fin 128)) (range280 z hz) (range1419 z hz)

theorem range1421 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1421 (u1421 z) :=
  Exact.Interval.add (Block011.row_sound (13 : Fin 128)) (range282 z hz) (range1417 z hz)

theorem range1422 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1422 (u1422 z) :=
  Exact.Interval.add (Block011.row_sound (14 : Fin 128)) (range285 z hz) (range1419 z hz)

theorem range1423 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1423 (u1423 z) :=
  Exact.Interval.mul (Block011.row_sound (15 : Fin 128)) (range1418 z hz) (range1422 z hz)

theorem range1424 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1424 (u1424 z) :=
  Exact.Interval.mul (Block011.row_sound (16 : Fin 128)) (range1420 z hz) (range1421 z hz)

theorem range1425 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1425 (u1425 z) :=
  Exact.Interval.neg (Block011.row_sound (17 : Fin 128)) (range1424 z hz)

theorem range1426 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1426 (u1426 z) :=
  Exact.Interval.add (Block011.row_sound (18 : Fin 128)) (range1423 z hz) (range1425 z hz)

theorem range1427 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1427 (u1427 z) :=
  Exact.Interval.add (Block011.row_sound (19 : Fin 128)) (range195 z hz) (range1417 z hz)

theorem range1428 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1428 (u1428 z) :=
  Exact.Interval.add (Block011.row_sound (20 : Fin 128)) (range196 z hz) (range1419 z hz)

theorem range1429 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1429 (u1429 z) :=
  Exact.Interval.mul (Block011.row_sound (21 : Fin 128)) (range1418 z hz) (range1428 z hz)

theorem range1430 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1430 (u1430 z) :=
  Exact.Interval.mul (Block011.row_sound (22 : Fin 128)) (range1420 z hz) (range1427 z hz)

theorem range1431 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1431 (u1431 z) :=
  Exact.Interval.neg (Block011.row_sound (23 : Fin 128)) (range1430 z hz)

theorem range1432 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1432 (u1432 z) :=
  Exact.Interval.add (Block011.row_sound (24 : Fin 128)) (range1429 z hz) (range1431 z hz)

theorem range1433 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1433 (u1433 z) :=
  Exact.Interval.add (Block011.row_sound (25 : Fin 128)) (range195 z hz) (range981 z hz)

theorem range1434 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1434 (u1434 z) :=
  Exact.Interval.add (Block011.row_sound (26 : Fin 128)) (range196 z hz) (range1032 z hz)

theorem range1435 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1435 (u1435 z) :=
  Exact.Interval.mul (Block011.row_sound (27 : Fin 128)) (range1371 z hz) (range1434 z hz)

theorem range1436 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1436 (u1436 z) :=
  Exact.Interval.mul (Block011.row_sound (28 : Fin 128)) (range1372 z hz) (range1433 z hz)

theorem range1437 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1437 (u1437 z) :=
  Exact.Interval.neg (Block011.row_sound (29 : Fin 128)) (range1436 z hz)

theorem range1438 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1438 (u1438 z) :=
  Exact.Interval.add (Block011.row_sound (30 : Fin 128)) (range1435 z hz) (range1437 z hz)

theorem range1439 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1439 (u1439 z) :=
  Exact.Interval.add (Block011.row_sound (31 : Fin 128)) (range195 z hz) (range945 z hz)

theorem range1440 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1440 (u1440 z) :=
  Exact.Interval.add (Block011.row_sound (32 : Fin 128)) (range196 z hz) (range965 z hz)

theorem range1441 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1441 (u1441 z) :=
  Exact.Interval.mul (Block011.row_sound (33 : Fin 128)) (range1381 z hz) (range1440 z hz)

theorem range1442 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1442 (u1442 z) :=
  Exact.Interval.mul (Block011.row_sound (34 : Fin 128)) (range1382 z hz) (range1439 z hz)

theorem range1443 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1443 (u1443 z) :=
  Exact.Interval.neg (Block011.row_sound (35 : Fin 128)) (range1442 z hz)

theorem range1444 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1444 (u1444 z) :=
  Exact.Interval.add (Block011.row_sound (36 : Fin 128)) (range1441 z hz) (range1443 z hz)

theorem range1445 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1445 (u1445 z) :=
  Exact.Interval.add (Block011.row_sound (37 : Fin 128)) (range284 z hz) (range1032 z hz)

theorem range1446 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1446 (u1446 z) :=
  Exact.Interval.mul (Block011.row_sound (38 : Fin 128)) (range1371 z hz) (range1372 z hz)

theorem range1447 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1447 (u1447 z) :=
  Exact.Interval.mul (Block011.row_sound (39 : Fin 128)) (range1445 z hz) (range1371 z hz)

theorem range1448 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1448 (u1448 z) :=
  Exact.Interval.neg (Block011.row_sound (40 : Fin 128)) (range1447 z hz)

theorem range1449 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1449 (u1449 z) :=
  Exact.Interval.add (Block011.row_sound (41 : Fin 128)) (range1446 z hz) (range1448 z hz)

theorem range1450 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1450 (u1450 z) :=
  Exact.Interval.mul (Block011.row_sound (42 : Fin 128)) (range1445 z hz) (range1433 z hz)

theorem range1451 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1451 (u1451 z) :=
  Exact.Interval.neg (Block011.row_sound (43 : Fin 128)) (range1450 z hz)

theorem range1452 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1452 (u1452 z) :=
  Exact.Interval.add (Block011.row_sound (44 : Fin 128)) (range1435 z hz) (range1451 z hz)

theorem range1453 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1453 (u1453 z) :=
  Exact.Interval.add (Block011.row_sound (45 : Fin 128)) (range196 z hz) (range947 z hz)

theorem range1454 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1454 (u1454 z) :=
  Exact.Interval.mul (Block011.row_sound (46 : Fin 128)) (range946 z hz) (range1453 z hz)

theorem range1455 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1455 (u1455 z) :=
  Exact.Interval.mul (Block011.row_sound (47 : Fin 128)) (range948 z hz) (range1439 z hz)

theorem range1456 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1456 (u1456 z) :=
  Exact.Interval.neg (Block011.row_sound (48 : Fin 128)) (range1455 z hz)

theorem range1457 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1457 (u1457 z) :=
  Exact.Interval.add (Block011.row_sound (49 : Fin 128)) (range1454 z hz) (range1456 z hz)

theorem range1458 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1458 (u1458 z) :=
  Exact.Interval.mul (Block011.row_sound (50 : Fin 128)) (range955 z hz) (range1440 z hz)

theorem range1459 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1459 (u1459 z) :=
  Exact.Interval.mul (Block011.row_sound (51 : Fin 128)) (range972 z hz) (range1439 z hz)

theorem range1460 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1460 (u1460 z) :=
  Exact.Interval.neg (Block011.row_sound (52 : Fin 128)) (range1459 z hz)

theorem range1461 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1461 (u1461 z) :=
  Exact.Interval.add (Block011.row_sound (53 : Fin 128)) (range1458 z hz) (range1460 z hz)

theorem range1462 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1462 (u1462 z) :=
  Exact.Interval.add (Block011.row_sound (54 : Fin 128)) (range196 z hz) (range983 z hz)

theorem range1463 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1463 (u1463 z) :=
  Exact.Interval.mul (Block011.row_sound (55 : Fin 128)) (range1320 z hz) (range1462 z hz)

theorem range1464 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1464 (u1464 z) :=
  Exact.Interval.mul (Block011.row_sound (56 : Fin 128)) (range1366 z hz) (range1433 z hz)

theorem range1465 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1465 (u1465 z) :=
  Exact.Interval.neg (Block011.row_sound (57 : Fin 128)) (range1464 z hz)

theorem range1466 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1466 (u1466 z) :=
  Exact.Interval.add (Block011.row_sound (58 : Fin 128)) (range1463 z hz) (range1465 z hz)

theorem range1467 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1467 (u1467 z) :=
  Exact.Interval.mul (Block011.row_sound (59 : Fin 128)) (range991 z hz) (range1462 z hz)

theorem range1468 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1468 (u1468 z) :=
  Exact.Interval.mul (Block011.row_sound (60 : Fin 128)) (range992 z hz) (range1433 z hz)

theorem range1469 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1469 (u1469 z) :=
  Exact.Interval.neg (Block011.row_sound (61 : Fin 128)) (range1468 z hz)

theorem range1470 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1470 (u1470 z) :=
  Exact.Interval.add (Block011.row_sound (62 : Fin 128)) (range1467 z hz) (range1469 z hz)

theorem range1471 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1471 (u1471 z) :=
  Exact.Interval.add (Block011.row_sound (63 : Fin 128)) (range195 z hz) (range1001 z hz)

theorem range1472 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1472 (u1472 z) :=
  Exact.Interval.add (Block011.row_sound (64 : Fin 128)) (range196 z hz) (range1003 z hz)

theorem range1473 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1473 (u1473 z) :=
  Exact.Interval.mul (Block011.row_sound (65 : Fin 128)) (range1351 z hz) (range1472 z hz)

theorem range1474 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1474 (u1474 z) :=
  Exact.Interval.mul (Block011.row_sound (66 : Fin 128)) (range1352 z hz) (range1471 z hz)

theorem range1475 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1475 (u1475 z) :=
  Exact.Interval.neg (Block011.row_sound (67 : Fin 128)) (range1474 z hz)

theorem range1476 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1476 (u1476 z) :=
  Exact.Interval.add (Block011.row_sound (68 : Fin 128)) (range1473 z hz) (range1475 z hz)

theorem range1477 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1477 (u1477 z) :=
  Exact.Interval.mul (Block011.row_sound (69 : Fin 128)) (range1011 z hz) (range1472 z hz)

theorem range1478 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1478 (u1478 z) :=
  Exact.Interval.mul (Block011.row_sound (70 : Fin 128)) (range1012 z hz) (range1471 z hz)

theorem range1479 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1479 (u1479 z) :=
  Exact.Interval.neg (Block011.row_sound (71 : Fin 128)) (range1478 z hz)

theorem range1480 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1480 (u1480 z) :=
  Exact.Interval.add (Block011.row_sound (72 : Fin 128)) (range1477 z hz) (range1479 z hz)

theorem range1481 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1481 (u1481 z) :=
  Exact.Interval.add (Block011.row_sound (73 : Fin 128)) (range195 z hz) (range1021 z hz)

theorem range1482 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1482 (u1482 z) :=
  Exact.Interval.add (Block011.row_sound (74 : Fin 128)) (range196 z hz) (range1023 z hz)

theorem range1483 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1483 (u1483 z) :=
  Exact.Interval.mul (Block011.row_sound (75 : Fin 128)) (range1326 z hz) (range1482 z hz)

theorem range1484 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1484 (u1484 z) :=
  Exact.Interval.mul (Block011.row_sound (76 : Fin 128)) (range1327 z hz) (range1481 z hz)

theorem range1485 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1485 (u1485 z) :=
  Exact.Interval.neg (Block011.row_sound (77 : Fin 128)) (range1484 z hz)

theorem range1486 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1486 (u1486 z) :=
  Exact.Interval.add (Block011.row_sound (78 : Fin 128)) (range1483 z hz) (range1485 z hz)

theorem range1487 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1487 (u1487 z) :=
  Exact.Interval.add (Block011.row_sound (79 : Fin 128)) (range273 z hz) (range1417 z hz)

theorem range1488 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1488 (u1488 z) :=
  Exact.Interval.add (Block011.row_sound (80 : Fin 128)) (range276 z hz) (range1419 z hz)

theorem range1489 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1489 (u1489 z) :=
  Exact.Interval.mul (Block011.row_sound (81 : Fin 128)) (range1487 z hz) (range1420 z hz)

theorem range1490 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1490 (u1490 z) :=
  Exact.Interval.mul (Block011.row_sound (82 : Fin 128)) (range1488 z hz) (range1418 z hz)

theorem range1491 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1491 (u1491 z) :=
  Exact.Interval.neg (Block011.row_sound (83 : Fin 128)) (range1490 z hz)

theorem range1492 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1492 (u1492 z) :=
  Exact.Interval.add (Block011.row_sound (84 : Fin 128)) (range1489 z hz) (range1491 z hz)

theorem range1493 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1493 (u1493 z) :=
  Exact.Interval.add (Block011.row_sound (85 : Fin 128)) (range200 z hz) (range1419 z hz)

theorem range1494 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1494 (u1494 z) :=
  Exact.Interval.mul (Block011.row_sound (86 : Fin 128)) (range1487 z hz) (range1493 z hz)

theorem range1495 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1495 (u1495 z) :=
  Exact.Interval.mul (Block011.row_sound (87 : Fin 128)) (range1488 z hz) (range1427 z hz)

theorem range1496 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1496 (u1496 z) :=
  Exact.Interval.neg (Block011.row_sound (88 : Fin 128)) (range1495 z hz)

theorem range1497 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1497 (u1497 z) :=
  Exact.Interval.add (Block011.row_sound (89 : Fin 128)) (range1494 z hz) (range1496 z hz)

theorem range1498 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1498 (u1498 z) :=
  Exact.Interval.add (Block011.row_sound (90 : Fin 128)) (range195 z hz) (range1055 z hz)

theorem range1499 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1499 (u1499 z) :=
  Exact.Interval.add (Block011.row_sound (91 : Fin 128)) (range200 z hz) (range1057 z hz)

theorem range1500 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1500 (u1500 z) :=
  Exact.Interval.mul (Block011.row_sound (92 : Fin 128)) (range1288 z hz) (range1499 z hz)

theorem range1501 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1501 (u1501 z) :=
  Exact.Interval.mul (Block011.row_sound (93 : Fin 128)) (range1289 z hz) (range1498 z hz)

theorem range1502 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1502 (u1502 z) :=
  Exact.Interval.neg (Block011.row_sound (94 : Fin 128)) (range1501 z hz)

theorem range1503 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1503 (u1503 z) :=
  Exact.Interval.add (Block011.row_sound (95 : Fin 128)) (range1500 z hz) (range1502 z hz)

theorem range1504 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1504 (u1504 z) :=
  Exact.Interval.add (Block011.row_sound (96 : Fin 128)) (range200 z hz) (range1032 z hz)

theorem range1505 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1505 (u1505 z) :=
  Exact.Interval.mul (Block011.row_sound (97 : Fin 128)) (range1320 z hz) (range1504 z hz)

theorem range1506 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1506 (u1506 z) :=
  Exact.Interval.mul (Block011.row_sound (98 : Fin 128)) (range1321 z hz) (range1433 z hz)

theorem range1507 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1507 (u1507 z) :=
  Exact.Interval.neg (Block011.row_sound (99 : Fin 128)) (range1506 z hz)

theorem range1508 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1508 (u1508 z) :=
  Exact.Interval.add (Block011.row_sound (100 : Fin 128)) (range1505 z hz) (range1507 z hz)

theorem range1509 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1509 (u1509 z) :=
  Exact.Interval.mul (Block011.row_sound (101 : Fin 128)) (range1433 z hz) (range1321 z hz)

theorem range1510 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1510 (u1510 z) :=
  Exact.Interval.mul (Block011.row_sound (102 : Fin 128)) (range1434 z hz) (range1320 z hz)

theorem range1511 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1511 (u1511 z) :=
  Exact.Interval.neg (Block011.row_sound (103 : Fin 128)) (range1510 z hz)

theorem range1512 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1512 (u1512 z) :=
  Exact.Interval.add (Block011.row_sound (104 : Fin 128)) (range1509 z hz) (range1511 z hz)

theorem range1513 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1513 (u1513 z) :=
  Exact.Interval.mul (Block011.row_sound (105 : Fin 128)) (range1433 z hz) (range1504 z hz)

theorem range1514 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1514 (u1514 z) :=
  Exact.Interval.mul (Block011.row_sound (106 : Fin 128)) (range1434 z hz) (range1433 z hz)

theorem range1515 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1515 (u1515 z) :=
  Exact.Interval.neg (Block011.row_sound (107 : Fin 128)) (range1514 z hz)

theorem range1516 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1516 (u1516 z) :=
  Exact.Interval.add (Block011.row_sound (108 : Fin 128)) (range1513 z hz) (range1515 z hz)

theorem range1517 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1517 (u1517 z) :=
  Exact.Interval.neg (Block011.row_sound (109 : Fin 128)) (range195 z hz)

theorem range1518 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1518 (u1518 z) :=
  Exact.Interval.add (Block011.row_sound (110 : Fin 128)) (range214 z hz) (range1517 z hz)

theorem range1519 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1519 (u1519 z) :=
  Exact.Interval.neg (Block011.row_sound (111 : Fin 128)) (range196 z hz)

theorem range1520 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1520 (u1520 z) :=
  Exact.Interval.add (Block011.row_sound (112 : Fin 128)) (range215 z hz) (range1519 z hz)

theorem range1521 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1521 (u1521 z) :=
  Exact.Interval.add (Block011.row_sound (113 : Fin 128)) (range195 z hz) (range1517 z hz)

theorem range1522 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1522 (u1522 z) :=
  Exact.Interval.add (Block011.row_sound (114 : Fin 128)) (range200 z hz) (range1519 z hz)

theorem range1523 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1523 (u1523 z) :=
  Exact.Interval.mul (Block011.row_sound (115 : Fin 128)) (range1518 z hz) (range1522 z hz)

theorem range1524 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1524 (u1524 z) :=
  Exact.Interval.mul (Block011.row_sound (116 : Fin 128)) (range1520 z hz) (range1521 z hz)

theorem range1525 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1525 (u1525 z) :=
  Exact.Interval.neg (Block011.row_sound (117 : Fin 128)) (range1524 z hz)

theorem range1526 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1526 (u1526 z) :=
  Exact.Interval.add (Block011.row_sound (118 : Fin 128)) (range1523 z hz) (range1525 z hz)

theorem range1527 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1527 (u1527 z) :=
  Exact.Interval.mul (Block011.row_sound (119 : Fin 128)) (range1371 z hz) (range1504 z hz)

theorem range1528 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1528 (u1528 z) :=
  Exact.Interval.add (Block011.row_sound (120 : Fin 128)) (range1527 z hz) (range1451 z hz)

theorem range1529 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1529 (u1529 z) :=
  Exact.Interval.add (Block011.row_sound (121 : Fin 128)) (range200 z hz) (range947 z hz)

theorem range1530 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1530 (u1530 z) :=
  Exact.Interval.mul (Block011.row_sound (122 : Fin 128)) (range1439 z hz) (range1529 z hz)

theorem range1531 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1531 (u1531 z) :=
  Exact.Interval.mul (Block011.row_sound (123 : Fin 128)) (range1453 z hz) (range1439 z hz)

theorem range1532 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1532 (u1532 z) :=
  Exact.Interval.neg (Block011.row_sound (124 : Fin 128)) (range1531 z hz)

theorem range1533 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1533 (u1533 z) :=
  Exact.Interval.add (Block011.row_sound (125 : Fin 128)) (range1530 z hz) (range1532 z hz)

theorem range1534 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1534 (u1534 z) :=
  Exact.Interval.mul (Block011.row_sound (126 : Fin 128)) (range946 z hz) (range1529 z hz)

theorem range1535 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1535 (u1535 z) :=
  Exact.Interval.add (Block011.row_sound (127 : Fin 128)) (range1534 z hz) (range1456 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b1021 b1032 b1049 b1055 b1057 b1080 b1273 b1288 b1289 b1304 b1306 b1308 b1371 b1403 b1417 b1419 b1427 b1433 b1439 b1440 b1445 b1481 b1487 b1488 b1493 b1498 b1499 b1504 b1517 b1518 b1519 b1520 b1521 b1529 b1536 b1537 b1538 b1539 b1540 b1541 b1542 b1543 b1544 b1545 b1546 b1547 b1548 b1549 b1550 b1551 b1552 b1553 b1554 b1555 b1556 b1557 b1558 b1559 b1560 b1561 b1562 b1563 b1564 b1565 b1566 b1567 b1568 b1569 b1570 b1571 b1572 b1573 b1574 b1575 b1576 b1577 b1578 b1579 b1580 b1581 b1582 b1583 b1584 b1585 b1586 b1587 b1588 b1589 b1590 b1591 b1592 b1593 b1594 b1595 b1596 b1597 b1598 b1599 b1600 b1601 b1602 b1603 b1604 b1605 b1606 b1607 b1608 b1609 b1610 b1611 b1612 b1613 b1614 b1615 b1616 b1617 b1618 b1619 b1620 b1621 b1622 b1623 b1624 b1625 b1626 b1627 b1628 b1629 b1630 b1631 b1632 b1633 b1634 b1635 b1636 b1637 b1638 b1639 b1640 b1641 b1642 b1643 b1644 b1645 b1646 b1647 b1648 b1649 b1650 b1651 b1652 b1653 b1654 b1655 b1656 b1657 b1658 b1659 b1660 b1661 b1662 b1663 b189 b195 b196 b200 b201 b210 b213 b215 b258 b262 b266 b270 b945 b947 b965 b981)
open DiskCovering.N27.Upper.Circuit (u1536 u1537 u1538 u1539 u1540 u1541 u1542 u1543 u1544 u1545 u1546 u1547 u1548 u1549 u1550 u1551 u1552 u1553 u1554 u1555 u1556 u1557 u1558 u1559 u1560 u1561 u1562 u1563 u1564 u1565 u1566 u1567 u1568 u1569 u1570 u1571 u1572 u1573 u1574 u1575 u1576 u1577 u1578 u1579 u1580 u1581 u1582 u1583 u1584 u1585 u1586 u1587 u1588 u1589 u1590 u1591 u1592 u1593 u1594 u1595 u1596 u1597 u1598 u1599 u1600 u1601 u1602 u1603 u1604 u1605 u1606 u1607 u1608 u1609 u1610 u1611 u1612 u1613 u1614 u1615 u1616 u1617 u1618 u1619 u1620 u1621 u1622 u1623 u1624 u1625 u1626 u1627 u1628 u1629 u1630 u1631 u1632 u1633 u1634 u1635 u1636 u1637 u1638 u1639 u1640 u1641 u1642 u1643 u1644 u1645 u1646 u1647 u1648 u1649 u1650 u1651 u1652 u1653 u1654 u1655 u1656 u1657 u1658 u1659 u1660 u1661 u1662 u1663)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block012

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add b200 b965 b1536,
  .mul b1439 b1536 b1537,
  .mul b1440 b1439 b1538,
  .neg b1538 b1539,
  .add b1537 b1539 b1540,
  .add b266 b1417 b1541,
  .add b270 b1419 b1542,
  .mul b1541 b1488 b1543,
  .mul b1542 b1487 b1544,
  .neg b1544 b1545,
  .add b1543 b1545 b1546,
  .mul b1541 b1493 b1547,
  .mul b1542 b1427 b1548,
  .neg b1548 b1549,
  .add b1547 b1549 b1550,
  .add b200 b1080 b1551,
  .mul b1049 b1551 b1552,
  .mul b1273 b1481 b1553,
  .neg b1553 b1554,
  .add b1552 b1554 b1555,
  .add b189 b1417 b1556,
  .add b201 b1419 b1557,
  .mul b1556 b1542 b1558,
  .mul b1557 b1541 b1559,
  .neg b1559 b1560,
  .add b1558 b1560 b1561,
  .mul b1556 b1493 b1562,
  .mul b1557 b1427 b1563,
  .neg b1563 b1564,
  .add b1562 b1564 b1565,
  .add b195 b1304 b1566,
  .add b200 b1306 b1567,
  .mul b1308 b1567 b1568,
  .mul b1403 b1566 b1569,
  .neg b1569 b1570,
  .add b1568 b1570 b1571,
  .add b189 b1517 b1572,
  .neg b200 b1573,
  .add b201 b1573 b1574,
  .add b266 b1517 b1575,
  .add b270 b1573 b1576,
  .mul b1572 b1576 b1577,
  .mul b1574 b1575 b1578,
  .neg b1578 b1579,
  .add b1577 b1579 b1580,
  .add b210 b1517 b1581,
  .add b213 b1573 b1582,
  .mul b1572 b1582 b1583,
  .mul b1574 b1581 b1584,
  .neg b1584 b1585,
  .add b1583 b1585 b1586,
  .add b210 b1304 b1587,
  .add b213 b1306 b1588,
  .mul b1308 b1588 b1589,
  .mul b1403 b1587 b1590,
  .neg b1590 b1591,
  .add b1589 b1591 b1592,
  .add b210 b1021 b1593,
  .add b213 b1080 b1594,
  .mul b1481 b1594 b1595,
  .mul b1551 b1593 b1596,
  .neg b1596 b1597,
  .add b1595 b1597 b1598,
  .add b215 b1573 b1599,
  .mul b1518 b1574 b1600,
  .mul b1599 b1572 b1601,
  .neg b1601 b1602,
  .add b1600 b1602 b1603,
  .mul b1518 b1582 b1604,
  .mul b1599 b1581 b1605,
  .neg b1605 b1606,
  .add b1604 b1606 b1607,
  .add b210 b1417 b1608,
  .add b213 b1419 b1609,
  .mul b1556 b1609 b1610,
  .mul b1557 b1608 b1611,
  .neg b1611 b1612,
  .add b1610 b1612 b1613,
  .add b196 b1573 b1614,
  .mul b1521 b1599 b1615,
  .mul b1614 b1518 b1616,
  .neg b1616 b1617,
  .add b1615 b1617 b1618,
  .mul b1521 b1582 b1619,
  .mul b1614 b1581 b1620,
  .neg b1620 b1621,
  .add b1619 b1621 b1622,
  .add b213 b1519 b1623,
  .mul b1518 b1623 b1624,
  .mul b1520 b1581 b1625,
  .neg b1625 b1626,
  .add b1624 b1626 b1627,
  .mul b1049 b1594 b1628,
  .mul b1273 b1593 b1629,
  .neg b1629 b1630,
  .add b1628 b1630 b1631,
  .add b210 b1055 b1632,
  .add b213 b1057 b1633,
  .mul b1498 b1633 b1634,
  .mul b1499 b1632 b1635,
  .neg b1635 b1636,
  .add b1634 b1636 b1637,
  .mul b1288 b1633 b1638,
  .mul b1289 b1632 b1639,
  .neg b1639 b1640,
  .add b1638 b1640 b1641,
  .add b210 b981 b1642,
  .add b213 b1032 b1643,
  .mul b1433 b1643 b1644,
  .mul b1504 b1642 b1645,
  .neg b1645 b1646,
  .add b1644 b1646 b1647,
  .mul b1371 b1643 b1648,
  .mul b1445 b1642 b1649,
  .neg b1649 b1650,
  .add b1648 b1650 b1651,
  .add b210 b945 b1652,
  .add b213 b947 b1653,
  .mul b1439 b1653 b1654,
  .mul b1529 b1652 b1655,
  .neg b1655 b1656,
  .add b1654 b1656 b1657,
  .add b258 b1304 b1658,
  .add b262 b1306 b1659,
  .mul b1658 b1403 b1660,
  .mul b1659 b1308 b1661,
  .neg b1661 b1662,
  .add b1660 b1662 b1663]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block012

theorem range1536 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1536 (u1536 z) :=
  Exact.Interval.add (Block012.row_sound (0 : Fin 128)) (range200 z hz) (range965 z hz)

theorem range1537 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1537 (u1537 z) :=
  Exact.Interval.mul (Block012.row_sound (1 : Fin 128)) (range1439 z hz) (range1536 z hz)

theorem range1538 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1538 (u1538 z) :=
  Exact.Interval.mul (Block012.row_sound (2 : Fin 128)) (range1440 z hz) (range1439 z hz)

theorem range1539 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1539 (u1539 z) :=
  Exact.Interval.neg (Block012.row_sound (3 : Fin 128)) (range1538 z hz)

theorem range1540 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1540 (u1540 z) :=
  Exact.Interval.add (Block012.row_sound (4 : Fin 128)) (range1537 z hz) (range1539 z hz)

theorem range1541 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1541 (u1541 z) :=
  Exact.Interval.add (Block012.row_sound (5 : Fin 128)) (range266 z hz) (range1417 z hz)

theorem range1542 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1542 (u1542 z) :=
  Exact.Interval.add (Block012.row_sound (6 : Fin 128)) (range270 z hz) (range1419 z hz)

theorem range1543 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1543 (u1543 z) :=
  Exact.Interval.mul (Block012.row_sound (7 : Fin 128)) (range1541 z hz) (range1488 z hz)

theorem range1544 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1544 (u1544 z) :=
  Exact.Interval.mul (Block012.row_sound (8 : Fin 128)) (range1542 z hz) (range1487 z hz)

theorem range1545 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1545 (u1545 z) :=
  Exact.Interval.neg (Block012.row_sound (9 : Fin 128)) (range1544 z hz)

theorem range1546 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1546 (u1546 z) :=
  Exact.Interval.add (Block012.row_sound (10 : Fin 128)) (range1543 z hz) (range1545 z hz)

theorem range1547 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1547 (u1547 z) :=
  Exact.Interval.mul (Block012.row_sound (11 : Fin 128)) (range1541 z hz) (range1493 z hz)

theorem range1548 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1548 (u1548 z) :=
  Exact.Interval.mul (Block012.row_sound (12 : Fin 128)) (range1542 z hz) (range1427 z hz)

theorem range1549 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1549 (u1549 z) :=
  Exact.Interval.neg (Block012.row_sound (13 : Fin 128)) (range1548 z hz)

theorem range1550 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1550 (u1550 z) :=
  Exact.Interval.add (Block012.row_sound (14 : Fin 128)) (range1547 z hz) (range1549 z hz)

theorem range1551 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1551 (u1551 z) :=
  Exact.Interval.add (Block012.row_sound (15 : Fin 128)) (range200 z hz) (range1080 z hz)

theorem range1552 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1552 (u1552 z) :=
  Exact.Interval.mul (Block012.row_sound (16 : Fin 128)) (range1049 z hz) (range1551 z hz)

theorem range1553 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1553 (u1553 z) :=
  Exact.Interval.mul (Block012.row_sound (17 : Fin 128)) (range1273 z hz) (range1481 z hz)

theorem range1554 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1554 (u1554 z) :=
  Exact.Interval.neg (Block012.row_sound (18 : Fin 128)) (range1553 z hz)

theorem range1555 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1555 (u1555 z) :=
  Exact.Interval.add (Block012.row_sound (19 : Fin 128)) (range1552 z hz) (range1554 z hz)

theorem range1556 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1556 (u1556 z) :=
  Exact.Interval.add (Block012.row_sound (20 : Fin 128)) (range189 z hz) (range1417 z hz)

theorem range1557 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1557 (u1557 z) :=
  Exact.Interval.add (Block012.row_sound (21 : Fin 128)) (range201 z hz) (range1419 z hz)

theorem range1558 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1558 (u1558 z) :=
  Exact.Interval.mul (Block012.row_sound (22 : Fin 128)) (range1556 z hz) (range1542 z hz)

theorem range1559 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1559 (u1559 z) :=
  Exact.Interval.mul (Block012.row_sound (23 : Fin 128)) (range1557 z hz) (range1541 z hz)

theorem range1560 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1560 (u1560 z) :=
  Exact.Interval.neg (Block012.row_sound (24 : Fin 128)) (range1559 z hz)

theorem range1561 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1561 (u1561 z) :=
  Exact.Interval.add (Block012.row_sound (25 : Fin 128)) (range1558 z hz) (range1560 z hz)

theorem range1562 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1562 (u1562 z) :=
  Exact.Interval.mul (Block012.row_sound (26 : Fin 128)) (range1556 z hz) (range1493 z hz)

theorem range1563 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1563 (u1563 z) :=
  Exact.Interval.mul (Block012.row_sound (27 : Fin 128)) (range1557 z hz) (range1427 z hz)

theorem range1564 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1564 (u1564 z) :=
  Exact.Interval.neg (Block012.row_sound (28 : Fin 128)) (range1563 z hz)

theorem range1565 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1565 (u1565 z) :=
  Exact.Interval.add (Block012.row_sound (29 : Fin 128)) (range1562 z hz) (range1564 z hz)

theorem range1566 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1566 (u1566 z) :=
  Exact.Interval.add (Block012.row_sound (30 : Fin 128)) (range195 z hz) (range1304 z hz)

theorem range1567 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1567 (u1567 z) :=
  Exact.Interval.add (Block012.row_sound (31 : Fin 128)) (range200 z hz) (range1306 z hz)

theorem range1568 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1568 (u1568 z) :=
  Exact.Interval.mul (Block012.row_sound (32 : Fin 128)) (range1308 z hz) (range1567 z hz)

theorem range1569 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1569 (u1569 z) :=
  Exact.Interval.mul (Block012.row_sound (33 : Fin 128)) (range1403 z hz) (range1566 z hz)

theorem range1570 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1570 (u1570 z) :=
  Exact.Interval.neg (Block012.row_sound (34 : Fin 128)) (range1569 z hz)

theorem range1571 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1571 (u1571 z) :=
  Exact.Interval.add (Block012.row_sound (35 : Fin 128)) (range1568 z hz) (range1570 z hz)

theorem range1572 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1572 (u1572 z) :=
  Exact.Interval.add (Block012.row_sound (36 : Fin 128)) (range189 z hz) (range1517 z hz)

theorem range1573 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1573 (u1573 z) :=
  Exact.Interval.neg (Block012.row_sound (37 : Fin 128)) (range200 z hz)

theorem range1574 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1574 (u1574 z) :=
  Exact.Interval.add (Block012.row_sound (38 : Fin 128)) (range201 z hz) (range1573 z hz)

theorem range1575 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1575 (u1575 z) :=
  Exact.Interval.add (Block012.row_sound (39 : Fin 128)) (range266 z hz) (range1517 z hz)

theorem range1576 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1576 (u1576 z) :=
  Exact.Interval.add (Block012.row_sound (40 : Fin 128)) (range270 z hz) (range1573 z hz)

theorem range1577 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1577 (u1577 z) :=
  Exact.Interval.mul (Block012.row_sound (41 : Fin 128)) (range1572 z hz) (range1576 z hz)

theorem range1578 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1578 (u1578 z) :=
  Exact.Interval.mul (Block012.row_sound (42 : Fin 128)) (range1574 z hz) (range1575 z hz)

theorem range1579 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1579 (u1579 z) :=
  Exact.Interval.neg (Block012.row_sound (43 : Fin 128)) (range1578 z hz)

theorem range1580 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1580 (u1580 z) :=
  Exact.Interval.add (Block012.row_sound (44 : Fin 128)) (range1577 z hz) (range1579 z hz)

theorem range1581 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1581 (u1581 z) :=
  Exact.Interval.add (Block012.row_sound (45 : Fin 128)) (range210 z hz) (range1517 z hz)

theorem range1582 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1582 (u1582 z) :=
  Exact.Interval.add (Block012.row_sound (46 : Fin 128)) (range213 z hz) (range1573 z hz)

theorem range1583 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1583 (u1583 z) :=
  Exact.Interval.mul (Block012.row_sound (47 : Fin 128)) (range1572 z hz) (range1582 z hz)

theorem range1584 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1584 (u1584 z) :=
  Exact.Interval.mul (Block012.row_sound (48 : Fin 128)) (range1574 z hz) (range1581 z hz)

theorem range1585 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1585 (u1585 z) :=
  Exact.Interval.neg (Block012.row_sound (49 : Fin 128)) (range1584 z hz)

theorem range1586 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1586 (u1586 z) :=
  Exact.Interval.add (Block012.row_sound (50 : Fin 128)) (range1583 z hz) (range1585 z hz)

theorem range1587 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1587 (u1587 z) :=
  Exact.Interval.add (Block012.row_sound (51 : Fin 128)) (range210 z hz) (range1304 z hz)

theorem range1588 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1588 (u1588 z) :=
  Exact.Interval.add (Block012.row_sound (52 : Fin 128)) (range213 z hz) (range1306 z hz)

theorem range1589 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1589 (u1589 z) :=
  Exact.Interval.mul (Block012.row_sound (53 : Fin 128)) (range1308 z hz) (range1588 z hz)

theorem range1590 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1590 (u1590 z) :=
  Exact.Interval.mul (Block012.row_sound (54 : Fin 128)) (range1403 z hz) (range1587 z hz)

theorem range1591 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1591 (u1591 z) :=
  Exact.Interval.neg (Block012.row_sound (55 : Fin 128)) (range1590 z hz)

theorem range1592 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1592 (u1592 z) :=
  Exact.Interval.add (Block012.row_sound (56 : Fin 128)) (range1589 z hz) (range1591 z hz)

theorem range1593 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1593 (u1593 z) :=
  Exact.Interval.add (Block012.row_sound (57 : Fin 128)) (range210 z hz) (range1021 z hz)

theorem range1594 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1594 (u1594 z) :=
  Exact.Interval.add (Block012.row_sound (58 : Fin 128)) (range213 z hz) (range1080 z hz)

theorem range1595 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1595 (u1595 z) :=
  Exact.Interval.mul (Block012.row_sound (59 : Fin 128)) (range1481 z hz) (range1594 z hz)

theorem range1596 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1596 (u1596 z) :=
  Exact.Interval.mul (Block012.row_sound (60 : Fin 128)) (range1551 z hz) (range1593 z hz)

theorem range1597 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1597 (u1597 z) :=
  Exact.Interval.neg (Block012.row_sound (61 : Fin 128)) (range1596 z hz)

theorem range1598 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1598 (u1598 z) :=
  Exact.Interval.add (Block012.row_sound (62 : Fin 128)) (range1595 z hz) (range1597 z hz)

theorem range1599 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1599 (u1599 z) :=
  Exact.Interval.add (Block012.row_sound (63 : Fin 128)) (range215 z hz) (range1573 z hz)

theorem range1600 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1600 (u1600 z) :=
  Exact.Interval.mul (Block012.row_sound (64 : Fin 128)) (range1518 z hz) (range1574 z hz)

theorem range1601 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1601 (u1601 z) :=
  Exact.Interval.mul (Block012.row_sound (65 : Fin 128)) (range1599 z hz) (range1572 z hz)

theorem range1602 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1602 (u1602 z) :=
  Exact.Interval.neg (Block012.row_sound (66 : Fin 128)) (range1601 z hz)

theorem range1603 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1603 (u1603 z) :=
  Exact.Interval.add (Block012.row_sound (67 : Fin 128)) (range1600 z hz) (range1602 z hz)

theorem range1604 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1604 (u1604 z) :=
  Exact.Interval.mul (Block012.row_sound (68 : Fin 128)) (range1518 z hz) (range1582 z hz)

theorem range1605 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1605 (u1605 z) :=
  Exact.Interval.mul (Block012.row_sound (69 : Fin 128)) (range1599 z hz) (range1581 z hz)

theorem range1606 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1606 (u1606 z) :=
  Exact.Interval.neg (Block012.row_sound (70 : Fin 128)) (range1605 z hz)

theorem range1607 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1607 (u1607 z) :=
  Exact.Interval.add (Block012.row_sound (71 : Fin 128)) (range1604 z hz) (range1606 z hz)

theorem range1608 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1608 (u1608 z) :=
  Exact.Interval.add (Block012.row_sound (72 : Fin 128)) (range210 z hz) (range1417 z hz)

theorem range1609 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1609 (u1609 z) :=
  Exact.Interval.add (Block012.row_sound (73 : Fin 128)) (range213 z hz) (range1419 z hz)

theorem range1610 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1610 (u1610 z) :=
  Exact.Interval.mul (Block012.row_sound (74 : Fin 128)) (range1556 z hz) (range1609 z hz)

theorem range1611 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1611 (u1611 z) :=
  Exact.Interval.mul (Block012.row_sound (75 : Fin 128)) (range1557 z hz) (range1608 z hz)

theorem range1612 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1612 (u1612 z) :=
  Exact.Interval.neg (Block012.row_sound (76 : Fin 128)) (range1611 z hz)

theorem range1613 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1613 (u1613 z) :=
  Exact.Interval.add (Block012.row_sound (77 : Fin 128)) (range1610 z hz) (range1612 z hz)

theorem range1614 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1614 (u1614 z) :=
  Exact.Interval.add (Block012.row_sound (78 : Fin 128)) (range196 z hz) (range1573 z hz)

theorem range1615 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1615 (u1615 z) :=
  Exact.Interval.mul (Block012.row_sound (79 : Fin 128)) (range1521 z hz) (range1599 z hz)

theorem range1616 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1616 (u1616 z) :=
  Exact.Interval.mul (Block012.row_sound (80 : Fin 128)) (range1614 z hz) (range1518 z hz)

theorem range1617 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1617 (u1617 z) :=
  Exact.Interval.neg (Block012.row_sound (81 : Fin 128)) (range1616 z hz)

theorem range1618 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1618 (u1618 z) :=
  Exact.Interval.add (Block012.row_sound (82 : Fin 128)) (range1615 z hz) (range1617 z hz)

theorem range1619 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1619 (u1619 z) :=
  Exact.Interval.mul (Block012.row_sound (83 : Fin 128)) (range1521 z hz) (range1582 z hz)

theorem range1620 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1620 (u1620 z) :=
  Exact.Interval.mul (Block012.row_sound (84 : Fin 128)) (range1614 z hz) (range1581 z hz)

theorem range1621 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1621 (u1621 z) :=
  Exact.Interval.neg (Block012.row_sound (85 : Fin 128)) (range1620 z hz)

theorem range1622 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1622 (u1622 z) :=
  Exact.Interval.add (Block012.row_sound (86 : Fin 128)) (range1619 z hz) (range1621 z hz)

theorem range1623 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1623 (u1623 z) :=
  Exact.Interval.add (Block012.row_sound (87 : Fin 128)) (range213 z hz) (range1519 z hz)

theorem range1624 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1624 (u1624 z) :=
  Exact.Interval.mul (Block012.row_sound (88 : Fin 128)) (range1518 z hz) (range1623 z hz)

theorem range1625 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1625 (u1625 z) :=
  Exact.Interval.mul (Block012.row_sound (89 : Fin 128)) (range1520 z hz) (range1581 z hz)

theorem range1626 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1626 (u1626 z) :=
  Exact.Interval.neg (Block012.row_sound (90 : Fin 128)) (range1625 z hz)

theorem range1627 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1627 (u1627 z) :=
  Exact.Interval.add (Block012.row_sound (91 : Fin 128)) (range1624 z hz) (range1626 z hz)

theorem range1628 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1628 (u1628 z) :=
  Exact.Interval.mul (Block012.row_sound (92 : Fin 128)) (range1049 z hz) (range1594 z hz)

theorem range1629 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1629 (u1629 z) :=
  Exact.Interval.mul (Block012.row_sound (93 : Fin 128)) (range1273 z hz) (range1593 z hz)

theorem range1630 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1630 (u1630 z) :=
  Exact.Interval.neg (Block012.row_sound (94 : Fin 128)) (range1629 z hz)

theorem range1631 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1631 (u1631 z) :=
  Exact.Interval.add (Block012.row_sound (95 : Fin 128)) (range1628 z hz) (range1630 z hz)

theorem range1632 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1632 (u1632 z) :=
  Exact.Interval.add (Block012.row_sound (96 : Fin 128)) (range210 z hz) (range1055 z hz)

theorem range1633 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1633 (u1633 z) :=
  Exact.Interval.add (Block012.row_sound (97 : Fin 128)) (range213 z hz) (range1057 z hz)

theorem range1634 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1634 (u1634 z) :=
  Exact.Interval.mul (Block012.row_sound (98 : Fin 128)) (range1498 z hz) (range1633 z hz)

theorem range1635 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1635 (u1635 z) :=
  Exact.Interval.mul (Block012.row_sound (99 : Fin 128)) (range1499 z hz) (range1632 z hz)

theorem range1636 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1636 (u1636 z) :=
  Exact.Interval.neg (Block012.row_sound (100 : Fin 128)) (range1635 z hz)

theorem range1637 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1637 (u1637 z) :=
  Exact.Interval.add (Block012.row_sound (101 : Fin 128)) (range1634 z hz) (range1636 z hz)

theorem range1638 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1638 (u1638 z) :=
  Exact.Interval.mul (Block012.row_sound (102 : Fin 128)) (range1288 z hz) (range1633 z hz)

theorem range1639 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1639 (u1639 z) :=
  Exact.Interval.mul (Block012.row_sound (103 : Fin 128)) (range1289 z hz) (range1632 z hz)

theorem range1640 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1640 (u1640 z) :=
  Exact.Interval.neg (Block012.row_sound (104 : Fin 128)) (range1639 z hz)

theorem range1641 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1641 (u1641 z) :=
  Exact.Interval.add (Block012.row_sound (105 : Fin 128)) (range1638 z hz) (range1640 z hz)

theorem range1642 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1642 (u1642 z) :=
  Exact.Interval.add (Block012.row_sound (106 : Fin 128)) (range210 z hz) (range981 z hz)

theorem range1643 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1643 (u1643 z) :=
  Exact.Interval.add (Block012.row_sound (107 : Fin 128)) (range213 z hz) (range1032 z hz)

theorem range1644 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1644 (u1644 z) :=
  Exact.Interval.mul (Block012.row_sound (108 : Fin 128)) (range1433 z hz) (range1643 z hz)

theorem range1645 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1645 (u1645 z) :=
  Exact.Interval.mul (Block012.row_sound (109 : Fin 128)) (range1504 z hz) (range1642 z hz)

theorem range1646 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1646 (u1646 z) :=
  Exact.Interval.neg (Block012.row_sound (110 : Fin 128)) (range1645 z hz)

theorem range1647 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1647 (u1647 z) :=
  Exact.Interval.add (Block012.row_sound (111 : Fin 128)) (range1644 z hz) (range1646 z hz)

theorem range1648 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1648 (u1648 z) :=
  Exact.Interval.mul (Block012.row_sound (112 : Fin 128)) (range1371 z hz) (range1643 z hz)

theorem range1649 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1649 (u1649 z) :=
  Exact.Interval.mul (Block012.row_sound (113 : Fin 128)) (range1445 z hz) (range1642 z hz)

theorem range1650 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1650 (u1650 z) :=
  Exact.Interval.neg (Block012.row_sound (114 : Fin 128)) (range1649 z hz)

theorem range1651 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1651 (u1651 z) :=
  Exact.Interval.add (Block012.row_sound (115 : Fin 128)) (range1648 z hz) (range1650 z hz)

theorem range1652 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1652 (u1652 z) :=
  Exact.Interval.add (Block012.row_sound (116 : Fin 128)) (range210 z hz) (range945 z hz)

theorem range1653 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1653 (u1653 z) :=
  Exact.Interval.add (Block012.row_sound (117 : Fin 128)) (range213 z hz) (range947 z hz)

theorem range1654 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1654 (u1654 z) :=
  Exact.Interval.mul (Block012.row_sound (118 : Fin 128)) (range1439 z hz) (range1653 z hz)

theorem range1655 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1655 (u1655 z) :=
  Exact.Interval.mul (Block012.row_sound (119 : Fin 128)) (range1529 z hz) (range1652 z hz)

theorem range1656 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1656 (u1656 z) :=
  Exact.Interval.neg (Block012.row_sound (120 : Fin 128)) (range1655 z hz)

theorem range1657 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1657 (u1657 z) :=
  Exact.Interval.add (Block012.row_sound (121 : Fin 128)) (range1654 z hz) (range1656 z hz)

theorem range1658 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1658 (u1658 z) :=
  Exact.Interval.add (Block012.row_sound (122 : Fin 128)) (range258 z hz) (range1304 z hz)

theorem range1659 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1659 (u1659 z) :=
  Exact.Interval.add (Block012.row_sound (123 : Fin 128)) (range262 z hz) (range1306 z hz)

theorem range1660 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1660 (u1660 z) :=
  Exact.Interval.mul (Block012.row_sound (124 : Fin 128)) (range1658 z hz) (range1403 z hz)

theorem range1661 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1661 (u1661 z) :=
  Exact.Interval.mul (Block012.row_sound (125 : Fin 128)) (range1659 z hz) (range1308 z hz)

theorem range1662 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1662 (u1662 z) :=
  Exact.Interval.neg (Block012.row_sound (126 : Fin 128)) (range1661 z hz)

theorem range1663 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1663 (u1663 z) :=
  Exact.Interval.add (Block012.row_sound (127 : Fin 128)) (range1660 z hz) (range1662 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b1032 b1049 b1057 b1080 b1111 b1131 b1135 b1151 b1155 b1161 b1162 b1177 b1185 b1192 b1193 b1198 b1253 b1254 b1266 b1268 b1280 b1282 b1288 b1296 b1298 b1304 b1306 b1419 b1518 b1519 b1520 b1556 b1557 b1572 b1593 b1594 b1632 b1633 b1642 b1643 b1658 b1659 b1664 b1665 b1666 b1667 b1668 b1669 b1670 b1671 b1672 b1673 b1674 b1675 b1676 b1677 b1678 b1679 b1680 b1681 b1682 b1683 b1684 b1685 b1686 b1687 b1688 b1689 b1690 b1691 b1692 b1693 b1694 b1695 b1696 b1697 b1698 b1699 b1700 b1701 b1702 b1703 b1704 b1705 b1706 b1707 b1708 b1709 b1710 b1711 b1712 b1713 b1714 b1715 b1716 b1717 b1718 b1719 b1720 b1721 b1722 b1723 b1724 b1725 b1726 b1727 b1728 b1729 b1730 b1731 b1732 b1733 b1734 b1735 b1736 b1737 b1738 b1739 b1740 b1741 b1742 b1743 b1744 b1745 b1746 b1747 b1748 b1749 b1750 b1751 b1752 b1753 b1754 b1755 b1756 b1757 b1758 b1759 b1760 b1761 b1762 b1763 b1764 b1765 b1766 b1767 b1768 b1769 b1770 b1771 b1772 b1773 b1774 b1775 b1776 b1777 b1778 b1779 b1780 b1781 b1782 b1783 b1784 b1785 b1786 b1787 b1788 b1789 b1790 b1791 b181 b189 b193 b195 b196 b198 b201 b210 b213 b214 b215 b235 b238 b242 b246 b250 b254)
open DiskCovering.N27.Upper.Circuit (u1664 u1665 u1666 u1667 u1668 u1669 u1670 u1671 u1672 u1673 u1674 u1675 u1676 u1677 u1678 u1679 u1680 u1681 u1682 u1683 u1684 u1685 u1686 u1687 u1688 u1689 u1690 u1691 u1692 u1693 u1694 u1695 u1696 u1697 u1698 u1699 u1700 u1701 u1702 u1703 u1704 u1705 u1706 u1707 u1708 u1709 u1710 u1711 u1712 u1713 u1714 u1715 u1716 u1717 u1718 u1719 u1720 u1721 u1722 u1723 u1724 u1725 u1726 u1727 u1728 u1729 u1730 u1731 u1732 u1733 u1734 u1735 u1736 u1737 u1738 u1739 u1740 u1741 u1742 u1743 u1744 u1745 u1746 u1747 u1748 u1749 u1750 u1751 u1752 u1753 u1754 u1755 u1756 u1757 u1758 u1759 u1760 u1761 u1762 u1763 u1764 u1765 u1766 u1767 u1768 u1769 u1770 u1771 u1772 u1773 u1774 u1775 u1776 u1777 u1778 u1779 u1780 u1781 u1782 u1783 u1784 u1785 u1786 u1787 u1788 u1789 u1790 u1791)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block013

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add b189 b1304 b1664,
  .add b193 b1306 b1665,
  .mul b1658 b1665 b1666,
  .mul b1659 b1664 b1667,
  .neg b1667 b1668,
  .add b1666 b1668 b1669,
  .add b193 b1177 b1670,
  .mul b1185 b1670 b1671,
  .add b1671 b1266 b1672,
  .add b193 b1080 b1673,
  .mul b1198 b1673 b1674,
  .mul b1268 b1198 b1675,
  .neg b1675 b1676,
  .add b1674 b1676 b1677,
  .mul b1593 b1268 b1678,
  .mul b1594 b1198 b1679,
  .neg b1679 b1680,
  .add b1678 b1680 b1681,
  .mul b1593 b1673 b1682,
  .add b1682 b1680 b1683,
  .neg b210 b1684,
  .add b189 b1684 b1685,
  .neg b213 b1686,
  .add b201 b1686 b1687,
  .add b193 b1686 b1688,
  .mul b1685 b1688 b1689,
  .mul b1687 b1685 b1690,
  .neg b1690 b1691,
  .add b1689 b1691 b1692,
  .mul b1049 b1673 b1693,
  .add b1693 b1280 b1694,
  .add b193 b1057 b1695,
  .mul b1632 b1695 b1696,
  .mul b1633 b1282 b1697,
  .neg b1697 b1698,
  .add b1696 b1698 b1699,
  .mul b1288 b1695 b1700,
  .add b1700 b1296 b1701,
  .add b193 b1032 b1702,
  .mul b1642 b1702 b1703,
  .mul b1643 b1298 b1704,
  .neg b1704 b1705,
  .add b1703 b1705 b1706,
  .add b214 b1684 b1707,
  .add b215 b1686 b1708,
  .mul b1707 b1687 b1709,
  .mul b1708 b1685 b1710,
  .neg b1710 b1711,
  .add b1709 b1711 b1712,
  .mul b1707 b1688 b1713,
  .add b1713 b1711 b1714,
  .add b193 b1419 b1715,
  .mul b1556 b1715 b1716,
  .mul b1557 b1556 b1717,
  .neg b1717 b1718,
  .add b1716 b1718 b1719,
  .add b195 b1684 b1720,
  .add b196 b1686 b1721,
  .mul b1720 b1708 b1722,
  .mul b1721 b1707 b1723,
  .neg b1723 b1724,
  .add b1722 b1724 b1725,
  .mul b1720 b1688 b1726,
  .mul b1721 b1685 b1727,
  .neg b1727 b1728,
  .add b1726 b1728 b1729,
  .add b193 b1519 b1730,
  .mul b1518 b1730 b1731,
  .mul b1520 b1572 b1732,
  .neg b1732 b1733,
  .add b1731 b1733 b1734,
  .add b242 b1304 b1735,
  .add b246 b1306 b1736,
  .mul b1735 b1659 b1737,
  .mul b1736 b1658 b1738,
  .neg b1738 b1739,
  .add b1737 b1739 b1740,
  .add b181 b1304 b1741,
  .add b198 b1306 b1742,
  .mul b1735 b1742 b1743,
  .mul b1736 b1741 b1744,
  .neg b1744 b1745,
  .add b1743 b1745 b1746,
  .add b181 b1151 b1747,
  .add b198 b1253 b1748,
  .mul b1155 b1748 b1749,
  .mul b1254 b1747 b1750,
  .neg b1750 b1751,
  .add b1749 b1751 b1752,
  .add b181 b1111 b1753,
  .add b198 b1177 b1754,
  .mul b1192 b1754 b1755,
  .mul b1193 b1753 b1756,
  .neg b1756 b1757,
  .add b1755 b1757 b1758,
  .add b250 b1151 b1759,
  .add b254 b1253 b1760,
  .mul b1759 b1254 b1761,
  .mul b1760 b1155 b1762,
  .neg b1762 b1763,
  .add b1761 b1763 b1764,
  .mul b1759 b1748 b1765,
  .mul b1760 b1747 b1766,
  .neg b1766 b1767,
  .add b1765 b1767 b1768,
  .add b181 b1131 b1769,
  .add b198 b1161 b1770,
  .mul b1135 b1770 b1771,
  .mul b1162 b1769 b1772,
  .neg b1772 b1773,
  .add b1771 b1773 b1774,
  .mul b1192 b1193 b1775,
  .mul b1670 b1192 b1776,
  .neg b1776 b1777,
  .add b1775 b1777 b1778,
  .mul b1670 b1753 b1779,
  .neg b1779 b1780,
  .add b1755 b1780 b1781,
  .neg b193 b1782,
  .add b201 b1782 b1783,
  .add b198 b1782 b1784,
  .mul b1664 b1784 b1785,
  .mul b1783 b1741 b1786,
  .neg b1786 b1787,
  .add b1785 b1787 b1788,
  .add b235 b1304 b1789,
  .add b238 b1306 b1790,
  .mul b1789 b1736 b1791]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block013

theorem range1664 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1664 (u1664 z) :=
  Exact.Interval.add (Block013.row_sound (0 : Fin 128)) (range189 z hz) (range1304 z hz)

theorem range1665 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1665 (u1665 z) :=
  Exact.Interval.add (Block013.row_sound (1 : Fin 128)) (range193 z hz) (range1306 z hz)

theorem range1666 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1666 (u1666 z) :=
  Exact.Interval.mul (Block013.row_sound (2 : Fin 128)) (range1658 z hz) (range1665 z hz)

theorem range1667 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1667 (u1667 z) :=
  Exact.Interval.mul (Block013.row_sound (3 : Fin 128)) (range1659 z hz) (range1664 z hz)

theorem range1668 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1668 (u1668 z) :=
  Exact.Interval.neg (Block013.row_sound (4 : Fin 128)) (range1667 z hz)

theorem range1669 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1669 (u1669 z) :=
  Exact.Interval.add (Block013.row_sound (5 : Fin 128)) (range1666 z hz) (range1668 z hz)

theorem range1670 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1670 (u1670 z) :=
  Exact.Interval.add (Block013.row_sound (6 : Fin 128)) (range193 z hz) (range1177 z hz)

theorem range1671 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1671 (u1671 z) :=
  Exact.Interval.mul (Block013.row_sound (7 : Fin 128)) (range1185 z hz) (range1670 z hz)

theorem range1672 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1672 (u1672 z) :=
  Exact.Interval.add (Block013.row_sound (8 : Fin 128)) (range1671 z hz) (range1266 z hz)

theorem range1673 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1673 (u1673 z) :=
  Exact.Interval.add (Block013.row_sound (9 : Fin 128)) (range193 z hz) (range1080 z hz)

theorem range1674 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1674 (u1674 z) :=
  Exact.Interval.mul (Block013.row_sound (10 : Fin 128)) (range1198 z hz) (range1673 z hz)

theorem range1675 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1675 (u1675 z) :=
  Exact.Interval.mul (Block013.row_sound (11 : Fin 128)) (range1268 z hz) (range1198 z hz)

theorem range1676 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1676 (u1676 z) :=
  Exact.Interval.neg (Block013.row_sound (12 : Fin 128)) (range1675 z hz)

theorem range1677 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1677 (u1677 z) :=
  Exact.Interval.add (Block013.row_sound (13 : Fin 128)) (range1674 z hz) (range1676 z hz)

theorem range1678 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1678 (u1678 z) :=
  Exact.Interval.mul (Block013.row_sound (14 : Fin 128)) (range1593 z hz) (range1268 z hz)

theorem range1679 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1679 (u1679 z) :=
  Exact.Interval.mul (Block013.row_sound (15 : Fin 128)) (range1594 z hz) (range1198 z hz)

theorem range1680 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1680 (u1680 z) :=
  Exact.Interval.neg (Block013.row_sound (16 : Fin 128)) (range1679 z hz)

theorem range1681 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1681 (u1681 z) :=
  Exact.Interval.add (Block013.row_sound (17 : Fin 128)) (range1678 z hz) (range1680 z hz)

theorem range1682 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1682 (u1682 z) :=
  Exact.Interval.mul (Block013.row_sound (18 : Fin 128)) (range1593 z hz) (range1673 z hz)

theorem range1683 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1683 (u1683 z) :=
  Exact.Interval.add (Block013.row_sound (19 : Fin 128)) (range1682 z hz) (range1680 z hz)

theorem range1684 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1684 (u1684 z) :=
  Exact.Interval.neg (Block013.row_sound (20 : Fin 128)) (range210 z hz)

theorem range1685 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1685 (u1685 z) :=
  Exact.Interval.add (Block013.row_sound (21 : Fin 128)) (range189 z hz) (range1684 z hz)

theorem range1686 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1686 (u1686 z) :=
  Exact.Interval.neg (Block013.row_sound (22 : Fin 128)) (range213 z hz)

theorem range1687 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1687 (u1687 z) :=
  Exact.Interval.add (Block013.row_sound (23 : Fin 128)) (range201 z hz) (range1686 z hz)

theorem range1688 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1688 (u1688 z) :=
  Exact.Interval.add (Block013.row_sound (24 : Fin 128)) (range193 z hz) (range1686 z hz)

theorem range1689 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1689 (u1689 z) :=
  Exact.Interval.mul (Block013.row_sound (25 : Fin 128)) (range1685 z hz) (range1688 z hz)

theorem range1690 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1690 (u1690 z) :=
  Exact.Interval.mul (Block013.row_sound (26 : Fin 128)) (range1687 z hz) (range1685 z hz)

theorem range1691 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1691 (u1691 z) :=
  Exact.Interval.neg (Block013.row_sound (27 : Fin 128)) (range1690 z hz)

theorem range1692 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1692 (u1692 z) :=
  Exact.Interval.add (Block013.row_sound (28 : Fin 128)) (range1689 z hz) (range1691 z hz)

theorem range1693 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1693 (u1693 z) :=
  Exact.Interval.mul (Block013.row_sound (29 : Fin 128)) (range1049 z hz) (range1673 z hz)

theorem range1694 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1694 (u1694 z) :=
  Exact.Interval.add (Block013.row_sound (30 : Fin 128)) (range1693 z hz) (range1280 z hz)

theorem range1695 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1695 (u1695 z) :=
  Exact.Interval.add (Block013.row_sound (31 : Fin 128)) (range193 z hz) (range1057 z hz)

theorem range1696 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1696 (u1696 z) :=
  Exact.Interval.mul (Block013.row_sound (32 : Fin 128)) (range1632 z hz) (range1695 z hz)

theorem range1697 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1697 (u1697 z) :=
  Exact.Interval.mul (Block013.row_sound (33 : Fin 128)) (range1633 z hz) (range1282 z hz)

theorem range1698 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1698 (u1698 z) :=
  Exact.Interval.neg (Block013.row_sound (34 : Fin 128)) (range1697 z hz)

theorem range1699 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1699 (u1699 z) :=
  Exact.Interval.add (Block013.row_sound (35 : Fin 128)) (range1696 z hz) (range1698 z hz)

theorem range1700 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1700 (u1700 z) :=
  Exact.Interval.mul (Block013.row_sound (36 : Fin 128)) (range1288 z hz) (range1695 z hz)

theorem range1701 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1701 (u1701 z) :=
  Exact.Interval.add (Block013.row_sound (37 : Fin 128)) (range1700 z hz) (range1296 z hz)

theorem range1702 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1702 (u1702 z) :=
  Exact.Interval.add (Block013.row_sound (38 : Fin 128)) (range193 z hz) (range1032 z hz)

theorem range1703 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1703 (u1703 z) :=
  Exact.Interval.mul (Block013.row_sound (39 : Fin 128)) (range1642 z hz) (range1702 z hz)

theorem range1704 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1704 (u1704 z) :=
  Exact.Interval.mul (Block013.row_sound (40 : Fin 128)) (range1643 z hz) (range1298 z hz)

theorem range1705 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1705 (u1705 z) :=
  Exact.Interval.neg (Block013.row_sound (41 : Fin 128)) (range1704 z hz)

theorem range1706 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1706 (u1706 z) :=
  Exact.Interval.add (Block013.row_sound (42 : Fin 128)) (range1703 z hz) (range1705 z hz)

theorem range1707 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1707 (u1707 z) :=
  Exact.Interval.add (Block013.row_sound (43 : Fin 128)) (range214 z hz) (range1684 z hz)

theorem range1708 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1708 (u1708 z) :=
  Exact.Interval.add (Block013.row_sound (44 : Fin 128)) (range215 z hz) (range1686 z hz)

theorem range1709 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1709 (u1709 z) :=
  Exact.Interval.mul (Block013.row_sound (45 : Fin 128)) (range1707 z hz) (range1687 z hz)

theorem range1710 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1710 (u1710 z) :=
  Exact.Interval.mul (Block013.row_sound (46 : Fin 128)) (range1708 z hz) (range1685 z hz)

theorem range1711 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1711 (u1711 z) :=
  Exact.Interval.neg (Block013.row_sound (47 : Fin 128)) (range1710 z hz)

theorem range1712 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1712 (u1712 z) :=
  Exact.Interval.add (Block013.row_sound (48 : Fin 128)) (range1709 z hz) (range1711 z hz)

theorem range1713 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1713 (u1713 z) :=
  Exact.Interval.mul (Block013.row_sound (49 : Fin 128)) (range1707 z hz) (range1688 z hz)

theorem range1714 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1714 (u1714 z) :=
  Exact.Interval.add (Block013.row_sound (50 : Fin 128)) (range1713 z hz) (range1711 z hz)

theorem range1715 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1715 (u1715 z) :=
  Exact.Interval.add (Block013.row_sound (51 : Fin 128)) (range193 z hz) (range1419 z hz)

theorem range1716 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1716 (u1716 z) :=
  Exact.Interval.mul (Block013.row_sound (52 : Fin 128)) (range1556 z hz) (range1715 z hz)

theorem range1717 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1717 (u1717 z) :=
  Exact.Interval.mul (Block013.row_sound (53 : Fin 128)) (range1557 z hz) (range1556 z hz)

theorem range1718 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1718 (u1718 z) :=
  Exact.Interval.neg (Block013.row_sound (54 : Fin 128)) (range1717 z hz)

theorem range1719 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1719 (u1719 z) :=
  Exact.Interval.add (Block013.row_sound (55 : Fin 128)) (range1716 z hz) (range1718 z hz)

theorem range1720 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1720 (u1720 z) :=
  Exact.Interval.add (Block013.row_sound (56 : Fin 128)) (range195 z hz) (range1684 z hz)

theorem range1721 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1721 (u1721 z) :=
  Exact.Interval.add (Block013.row_sound (57 : Fin 128)) (range196 z hz) (range1686 z hz)

theorem range1722 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1722 (u1722 z) :=
  Exact.Interval.mul (Block013.row_sound (58 : Fin 128)) (range1720 z hz) (range1708 z hz)

theorem range1723 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1723 (u1723 z) :=
  Exact.Interval.mul (Block013.row_sound (59 : Fin 128)) (range1721 z hz) (range1707 z hz)

theorem range1724 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1724 (u1724 z) :=
  Exact.Interval.neg (Block013.row_sound (60 : Fin 128)) (range1723 z hz)

theorem range1725 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1725 (u1725 z) :=
  Exact.Interval.add (Block013.row_sound (61 : Fin 128)) (range1722 z hz) (range1724 z hz)

theorem range1726 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1726 (u1726 z) :=
  Exact.Interval.mul (Block013.row_sound (62 : Fin 128)) (range1720 z hz) (range1688 z hz)

theorem range1727 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1727 (u1727 z) :=
  Exact.Interval.mul (Block013.row_sound (63 : Fin 128)) (range1721 z hz) (range1685 z hz)

theorem range1728 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1728 (u1728 z) :=
  Exact.Interval.neg (Block013.row_sound (64 : Fin 128)) (range1727 z hz)

theorem range1729 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1729 (u1729 z) :=
  Exact.Interval.add (Block013.row_sound (65 : Fin 128)) (range1726 z hz) (range1728 z hz)

theorem range1730 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1730 (u1730 z) :=
  Exact.Interval.add (Block013.row_sound (66 : Fin 128)) (range193 z hz) (range1519 z hz)

theorem range1731 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1731 (u1731 z) :=
  Exact.Interval.mul (Block013.row_sound (67 : Fin 128)) (range1518 z hz) (range1730 z hz)

theorem range1732 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1732 (u1732 z) :=
  Exact.Interval.mul (Block013.row_sound (68 : Fin 128)) (range1520 z hz) (range1572 z hz)

theorem range1733 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1733 (u1733 z) :=
  Exact.Interval.neg (Block013.row_sound (69 : Fin 128)) (range1732 z hz)

theorem range1734 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1734 (u1734 z) :=
  Exact.Interval.add (Block013.row_sound (70 : Fin 128)) (range1731 z hz) (range1733 z hz)

theorem range1735 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1735 (u1735 z) :=
  Exact.Interval.add (Block013.row_sound (71 : Fin 128)) (range242 z hz) (range1304 z hz)

theorem range1736 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1736 (u1736 z) :=
  Exact.Interval.add (Block013.row_sound (72 : Fin 128)) (range246 z hz) (range1306 z hz)

theorem range1737 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1737 (u1737 z) :=
  Exact.Interval.mul (Block013.row_sound (73 : Fin 128)) (range1735 z hz) (range1659 z hz)

theorem range1738 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1738 (u1738 z) :=
  Exact.Interval.mul (Block013.row_sound (74 : Fin 128)) (range1736 z hz) (range1658 z hz)

theorem range1739 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1739 (u1739 z) :=
  Exact.Interval.neg (Block013.row_sound (75 : Fin 128)) (range1738 z hz)

theorem range1740 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1740 (u1740 z) :=
  Exact.Interval.add (Block013.row_sound (76 : Fin 128)) (range1737 z hz) (range1739 z hz)

theorem range1741 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1741 (u1741 z) :=
  Exact.Interval.add (Block013.row_sound (77 : Fin 128)) (range181 z hz) (range1304 z hz)

theorem range1742 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1742 (u1742 z) :=
  Exact.Interval.add (Block013.row_sound (78 : Fin 128)) (range198 z hz) (range1306 z hz)

theorem range1743 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1743 (u1743 z) :=
  Exact.Interval.mul (Block013.row_sound (79 : Fin 128)) (range1735 z hz) (range1742 z hz)

theorem range1744 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1744 (u1744 z) :=
  Exact.Interval.mul (Block013.row_sound (80 : Fin 128)) (range1736 z hz) (range1741 z hz)

theorem range1745 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1745 (u1745 z) :=
  Exact.Interval.neg (Block013.row_sound (81 : Fin 128)) (range1744 z hz)

theorem range1746 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1746 (u1746 z) :=
  Exact.Interval.add (Block013.row_sound (82 : Fin 128)) (range1743 z hz) (range1745 z hz)

theorem range1747 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1747 (u1747 z) :=
  Exact.Interval.add (Block013.row_sound (83 : Fin 128)) (range181 z hz) (range1151 z hz)

theorem range1748 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1748 (u1748 z) :=
  Exact.Interval.add (Block013.row_sound (84 : Fin 128)) (range198 z hz) (range1253 z hz)

theorem range1749 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1749 (u1749 z) :=
  Exact.Interval.mul (Block013.row_sound (85 : Fin 128)) (range1155 z hz) (range1748 z hz)

theorem range1750 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1750 (u1750 z) :=
  Exact.Interval.mul (Block013.row_sound (86 : Fin 128)) (range1254 z hz) (range1747 z hz)

theorem range1751 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1751 (u1751 z) :=
  Exact.Interval.neg (Block013.row_sound (87 : Fin 128)) (range1750 z hz)

theorem range1752 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1752 (u1752 z) :=
  Exact.Interval.add (Block013.row_sound (88 : Fin 128)) (range1749 z hz) (range1751 z hz)

theorem range1753 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1753 (u1753 z) :=
  Exact.Interval.add (Block013.row_sound (89 : Fin 128)) (range181 z hz) (range1111 z hz)

theorem range1754 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1754 (u1754 z) :=
  Exact.Interval.add (Block013.row_sound (90 : Fin 128)) (range198 z hz) (range1177 z hz)

theorem range1755 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1755 (u1755 z) :=
  Exact.Interval.mul (Block013.row_sound (91 : Fin 128)) (range1192 z hz) (range1754 z hz)

theorem range1756 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1756 (u1756 z) :=
  Exact.Interval.mul (Block013.row_sound (92 : Fin 128)) (range1193 z hz) (range1753 z hz)

theorem range1757 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1757 (u1757 z) :=
  Exact.Interval.neg (Block013.row_sound (93 : Fin 128)) (range1756 z hz)

theorem range1758 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1758 (u1758 z) :=
  Exact.Interval.add (Block013.row_sound (94 : Fin 128)) (range1755 z hz) (range1757 z hz)

theorem range1759 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1759 (u1759 z) :=
  Exact.Interval.add (Block013.row_sound (95 : Fin 128)) (range250 z hz) (range1151 z hz)

theorem range1760 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1760 (u1760 z) :=
  Exact.Interval.add (Block013.row_sound (96 : Fin 128)) (range254 z hz) (range1253 z hz)

theorem range1761 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1761 (u1761 z) :=
  Exact.Interval.mul (Block013.row_sound (97 : Fin 128)) (range1759 z hz) (range1254 z hz)

theorem range1762 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1762 (u1762 z) :=
  Exact.Interval.mul (Block013.row_sound (98 : Fin 128)) (range1760 z hz) (range1155 z hz)

theorem range1763 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1763 (u1763 z) :=
  Exact.Interval.neg (Block013.row_sound (99 : Fin 128)) (range1762 z hz)

theorem range1764 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1764 (u1764 z) :=
  Exact.Interval.add (Block013.row_sound (100 : Fin 128)) (range1761 z hz) (range1763 z hz)

theorem range1765 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1765 (u1765 z) :=
  Exact.Interval.mul (Block013.row_sound (101 : Fin 128)) (range1759 z hz) (range1748 z hz)

theorem range1766 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1766 (u1766 z) :=
  Exact.Interval.mul (Block013.row_sound (102 : Fin 128)) (range1760 z hz) (range1747 z hz)

theorem range1767 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1767 (u1767 z) :=
  Exact.Interval.neg (Block013.row_sound (103 : Fin 128)) (range1766 z hz)

theorem range1768 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1768 (u1768 z) :=
  Exact.Interval.add (Block013.row_sound (104 : Fin 128)) (range1765 z hz) (range1767 z hz)

theorem range1769 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1769 (u1769 z) :=
  Exact.Interval.add (Block013.row_sound (105 : Fin 128)) (range181 z hz) (range1131 z hz)

theorem range1770 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1770 (u1770 z) :=
  Exact.Interval.add (Block013.row_sound (106 : Fin 128)) (range198 z hz) (range1161 z hz)

theorem range1771 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1771 (u1771 z) :=
  Exact.Interval.mul (Block013.row_sound (107 : Fin 128)) (range1135 z hz) (range1770 z hz)

theorem range1772 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1772 (u1772 z) :=
  Exact.Interval.mul (Block013.row_sound (108 : Fin 128)) (range1162 z hz) (range1769 z hz)

theorem range1773 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1773 (u1773 z) :=
  Exact.Interval.neg (Block013.row_sound (109 : Fin 128)) (range1772 z hz)

theorem range1774 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1774 (u1774 z) :=
  Exact.Interval.add (Block013.row_sound (110 : Fin 128)) (range1771 z hz) (range1773 z hz)

theorem range1775 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1775 (u1775 z) :=
  Exact.Interval.mul (Block013.row_sound (111 : Fin 128)) (range1192 z hz) (range1193 z hz)

theorem range1776 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1776 (u1776 z) :=
  Exact.Interval.mul (Block013.row_sound (112 : Fin 128)) (range1670 z hz) (range1192 z hz)

theorem range1777 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1777 (u1777 z) :=
  Exact.Interval.neg (Block013.row_sound (113 : Fin 128)) (range1776 z hz)

theorem range1778 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1778 (u1778 z) :=
  Exact.Interval.add (Block013.row_sound (114 : Fin 128)) (range1775 z hz) (range1777 z hz)

theorem range1779 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1779 (u1779 z) :=
  Exact.Interval.mul (Block013.row_sound (115 : Fin 128)) (range1670 z hz) (range1753 z hz)

theorem range1780 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1780 (u1780 z) :=
  Exact.Interval.neg (Block013.row_sound (116 : Fin 128)) (range1779 z hz)

theorem range1781 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1781 (u1781 z) :=
  Exact.Interval.add (Block013.row_sound (117 : Fin 128)) (range1755 z hz) (range1780 z hz)

theorem range1782 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1782 (u1782 z) :=
  Exact.Interval.neg (Block013.row_sound (118 : Fin 128)) (range193 z hz)

theorem range1783 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1783 (u1783 z) :=
  Exact.Interval.add (Block013.row_sound (119 : Fin 128)) (range201 z hz) (range1782 z hz)

theorem range1784 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1784 (u1784 z) :=
  Exact.Interval.add (Block013.row_sound (120 : Fin 128)) (range198 z hz) (range1782 z hz)

theorem range1785 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1785 (u1785 z) :=
  Exact.Interval.mul (Block013.row_sound (121 : Fin 128)) (range1664 z hz) (range1784 z hz)

theorem range1786 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1786 (u1786 z) :=
  Exact.Interval.mul (Block013.row_sound (122 : Fin 128)) (range1783 z hz) (range1741 z hz)

theorem range1787 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1787 (u1787 z) :=
  Exact.Interval.neg (Block013.row_sound (123 : Fin 128)) (range1786 z hz)

theorem range1788 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1788 (u1788 z) :=
  Exact.Interval.add (Block013.row_sound (124 : Fin 128)) (range1785 z hz) (range1787 z hz)

theorem range1789 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1789 (u1789 z) :=
  Exact.Interval.add (Block013.row_sound (125 : Fin 128)) (range235 z hz) (range1304 z hz)

theorem range1790 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1790 (u1790 z) :=
  Exact.Interval.add (Block013.row_sound (126 : Fin 128)) (range238 z hz) (range1306 z hz)

theorem range1791 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1791 (u1791 z) :=
  Exact.Interval.mul (Block013.row_sound (127 : Fin 128)) (range1789 z hz) (range1736 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b1131 b1151 b1152 b1153 b1154 b1161 b1233 b1235 b1243 b1244 b1253 b1304 b1306 b1664 b1735 b1741 b1742 b1747 b1748 b1759 b1760 b1769 b1770 b1782 b1783 b1789 b1790 b1791 b1792 b1793 b1794 b1795 b1796 b1797 b1798 b1799 b1800 b1801 b1802 b1803 b1804 b1805 b1806 b1807 b1808 b1809 b181 b1810 b1811 b1812 b1813 b1814 b1815 b1816 b1817 b1818 b1819 b1820 b1821 b1822 b1823 b1824 b1825 b1826 b1827 b1828 b1829 b1830 b1831 b1832 b1833 b1834 b1835 b1836 b1837 b1838 b1839 b1840 b1841 b1842 b1843 b1844 b1845 b1846 b1847 b1848 b1849 b185 b1850 b1851 b1852 b1853 b1854 b1855 b1856 b1857 b1858 b1859 b1860 b1861 b1862 b1863 b1864 b1865 b1866 b1867 b1868 b1869 b1870 b1871 b1872 b1873 b1874 b1875 b1876 b1877 b1878 b1879 b1880 b1881 b1882 b1883 b1884 b1885 b1886 b1887 b1888 b1889 b189 b1890 b1891 b1892 b1893 b1894 b1895 b1896 b1897 b1898 b1899 b1900 b1901 b1902 b1903 b1904 b1905 b1906 b1907 b1908 b1909 b1910 b1911 b1912 b1913 b1914 b1915 b1916 b1917 b1918 b1919 b193 b198 b201 b204 b207 b235 b238 b242 b294)
open DiskCovering.N27.Upper.Circuit (u1792 u1793 u1794 u1795 u1796 u1797 u1798 u1799 u1800 u1801 u1802 u1803 u1804 u1805 u1806 u1807 u1808 u1809 u1810 u1811 u1812 u1813 u1814 u1815 u1816 u1817 u1818 u1819 u1820 u1821 u1822 u1823 u1824 u1825 u1826 u1827 u1828 u1829 u1830 u1831 u1832 u1833 u1834 u1835 u1836 u1837 u1838 u1839 u1840 u1841 u1842 u1843 u1844 u1845 u1846 u1847 u1848 u1849 u1850 u1851 u1852 u1853 u1854 u1855 u1856 u1857 u1858 u1859 u1860 u1861 u1862 u1863 u1864 u1865 u1866 u1867 u1868 u1869 u1870 u1871 u1872 u1873 u1874 u1875 u1876 u1877 u1878 u1879 u1880 u1881 u1882 u1883 u1884 u1885 u1886 u1887 u1888 u1889 u1890 u1891 u1892 u1893 u1894 u1895 u1896 u1897 u1898 u1899 u1900 u1901 u1902 u1903 u1904 u1905 u1906 u1907 u1908 u1909 u1910 u1911 u1912 u1913 u1914 u1915 u1916 u1917 u1918 u1919)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block014

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul b1790 b1735 b1792,
  .neg b1792 b1793,
  .add b1791 b1793 b1794,
  .mul b1789 b1742 b1795,
  .mul b1790 b1741 b1796,
  .neg b1796 b1797,
  .add b1795 b1797 b1798,
  .add b181 b1233 b1799,
  .add b198 b1235 b1800,
  .mul b1243 b1800 b1801,
  .mul b1244 b1799 b1802,
  .neg b1802 b1803,
  .add b1801 b1803 b1804,
  .neg b181 b1805,
  .add b189 b1805 b1806,
  .neg b198 b1807,
  .add b201 b1807 b1808,
  .add b235 b1805 b1809,
  .add b238 b1807 b1810,
  .mul b1806 b1810 b1811,
  .mul b1808 b1809 b1812,
  .neg b1812 b1813,
  .add b1811 b1813 b1814,
  .add b204 b1805 b1815,
  .add b207 b1807 b1816,
  .mul b1806 b1816 b1817,
  .mul b1808 b1815 b1818,
  .neg b1818 b1819,
  .add b1817 b1819 b1820,
  .add b204 b1304 b1821,
  .add b207 b1306 b1822,
  .mul b1789 b1822 b1823,
  .mul b1790 b1821 b1824,
  .neg b1824 b1825,
  .add b1823 b1825 b1826,
  .add b204 b1233 b1827,
  .add b207 b1235 b1828,
  .mul b1799 b1828 b1829,
  .mul b1800 b1827 b1830,
  .neg b1830 b1831,
  .add b1829 b1831 b1832,
  .add b193 b1807 b1833,
  .mul b1806 b1808 b1834,
  .mul b1833 b1806 b1835,
  .neg b1835 b1836,
  .add b1834 b1836 b1837,
  .mul b1833 b1815 b1838,
  .neg b1838 b1839,
  .add b1817 b1839 b1840,
  .add b207 b1782 b1841,
  .mul b1664 b1841 b1842,
  .mul b1783 b1821 b1843,
  .neg b1843 b1844,
  .add b1842 b1844 b1845,
  .mul b1243 b1828 b1846,
  .mul b1244 b1827 b1847,
  .neg b1847 b1848,
  .add b1846 b1848 b1849,
  .add b204 b1151 b1850,
  .add b207 b1253 b1851,
  .mul b1747 b1851 b1852,
  .mul b1748 b1850 b1853,
  .neg b1853 b1854,
  .add b1852 b1854 b1855,
  .mul b1759 b1851 b1856,
  .mul b1760 b1850 b1857,
  .neg b1857 b1858,
  .add b1856 b1858 b1859,
  .add b204 b1131 b1860,
  .add b207 b1161 b1861,
  .mul b1769 b1861 b1862,
  .mul b1770 b1860 b1863,
  .neg b1863 b1864,
  .add b1862 b1864 b1865,
  .add b294 b1306 b1866,
  .mul b1735 b1790 b1867,
  .mul b1866 b1789 b1868,
  .neg b1868 b1869,
  .add b1867 b1869 b1870,
  .mul b1735 b1822 b1871,
  .mul b1866 b1821 b1872,
  .neg b1872 b1873,
  .add b1871 b1873 b1874,
  .add b207 b1153 b1875,
  .mul b1152 b1875 b1876,
  .mul b1154 b1850 b1877,
  .neg b1877 b1878,
  .add b1876 b1878 b1879,
  .neg b204 b1880,
  .add b189 b1880 b1881,
  .neg b207 b1882,
  .add b201 b1882 b1883,
  .add b242 b1880 b1884,
  .add b294 b1882 b1885,
  .mul b1881 b1885 b1886,
  .mul b1883 b1884 b1887,
  .neg b1887 b1888,
  .add b1886 b1888 b1889,
  .add b181 b1880 b1890,
  .add b185 b1882 b1891,
  .mul b1881 b1891 b1892,
  .mul b1883 b1890 b1893,
  .neg b1893 b1894,
  .add b1892 b1894 b1895,
  .add b185 b1306 b1896,
  .mul b1735 b1896 b1897,
  .mul b1866 b1741 b1898,
  .neg b1898 b1899,
  .add b1897 b1899 b1900,
  .add b185 b1153 b1901,
  .mul b1850 b1901 b1902,
  .mul b1875 b1747 b1903,
  .neg b1903 b1904,
  .add b1902 b1904 b1905,
  .mul b1152 b1901 b1906,
  .mul b1154 b1747 b1907,
  .neg b1907 b1908,
  .add b1906 b1908 b1909,
  .add b185 b1235 b1910,
  .mul b1827 b1910 b1911,
  .mul b1828 b1799 b1912,
  .neg b1912 b1913,
  .add b1911 b1913 b1914,
  .mul b1243 b1910 b1915,
  .add b1915 b1803 b1916,
  .add b185 b1253 b1917,
  .mul b1850 b1917 b1918,
  .mul b1851 b1747 b1919]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block014

theorem range1792 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1792 (u1792 z) :=
  Exact.Interval.mul (Block014.row_sound (0 : Fin 128)) (range1790 z hz) (range1735 z hz)

theorem range1793 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1793 (u1793 z) :=
  Exact.Interval.neg (Block014.row_sound (1 : Fin 128)) (range1792 z hz)

theorem range1794 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1794 (u1794 z) :=
  Exact.Interval.add (Block014.row_sound (2 : Fin 128)) (range1791 z hz) (range1793 z hz)

theorem range1795 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1795 (u1795 z) :=
  Exact.Interval.mul (Block014.row_sound (3 : Fin 128)) (range1789 z hz) (range1742 z hz)

theorem range1796 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1796 (u1796 z) :=
  Exact.Interval.mul (Block014.row_sound (4 : Fin 128)) (range1790 z hz) (range1741 z hz)

theorem range1797 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1797 (u1797 z) :=
  Exact.Interval.neg (Block014.row_sound (5 : Fin 128)) (range1796 z hz)

theorem range1798 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1798 (u1798 z) :=
  Exact.Interval.add (Block014.row_sound (6 : Fin 128)) (range1795 z hz) (range1797 z hz)

theorem range1799 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1799 (u1799 z) :=
  Exact.Interval.add (Block014.row_sound (7 : Fin 128)) (range181 z hz) (range1233 z hz)

theorem range1800 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1800 (u1800 z) :=
  Exact.Interval.add (Block014.row_sound (8 : Fin 128)) (range198 z hz) (range1235 z hz)

theorem range1801 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1801 (u1801 z) :=
  Exact.Interval.mul (Block014.row_sound (9 : Fin 128)) (range1243 z hz) (range1800 z hz)

theorem range1802 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1802 (u1802 z) :=
  Exact.Interval.mul (Block014.row_sound (10 : Fin 128)) (range1244 z hz) (range1799 z hz)

theorem range1803 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1803 (u1803 z) :=
  Exact.Interval.neg (Block014.row_sound (11 : Fin 128)) (range1802 z hz)

theorem range1804 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1804 (u1804 z) :=
  Exact.Interval.add (Block014.row_sound (12 : Fin 128)) (range1801 z hz) (range1803 z hz)

theorem range1805 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1805 (u1805 z) :=
  Exact.Interval.neg (Block014.row_sound (13 : Fin 128)) (range181 z hz)

theorem range1806 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1806 (u1806 z) :=
  Exact.Interval.add (Block014.row_sound (14 : Fin 128)) (range189 z hz) (range1805 z hz)

theorem range1807 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1807 (u1807 z) :=
  Exact.Interval.neg (Block014.row_sound (15 : Fin 128)) (range198 z hz)

theorem range1808 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1808 (u1808 z) :=
  Exact.Interval.add (Block014.row_sound (16 : Fin 128)) (range201 z hz) (range1807 z hz)

theorem range1809 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1809 (u1809 z) :=
  Exact.Interval.add (Block014.row_sound (17 : Fin 128)) (range235 z hz) (range1805 z hz)

theorem range1810 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1810 (u1810 z) :=
  Exact.Interval.add (Block014.row_sound (18 : Fin 128)) (range238 z hz) (range1807 z hz)

theorem range1811 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1811 (u1811 z) :=
  Exact.Interval.mul (Block014.row_sound (19 : Fin 128)) (range1806 z hz) (range1810 z hz)

theorem range1812 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1812 (u1812 z) :=
  Exact.Interval.mul (Block014.row_sound (20 : Fin 128)) (range1808 z hz) (range1809 z hz)

theorem range1813 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1813 (u1813 z) :=
  Exact.Interval.neg (Block014.row_sound (21 : Fin 128)) (range1812 z hz)

theorem range1814 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1814 (u1814 z) :=
  Exact.Interval.add (Block014.row_sound (22 : Fin 128)) (range1811 z hz) (range1813 z hz)

theorem range1815 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1815 (u1815 z) :=
  Exact.Interval.add (Block014.row_sound (23 : Fin 128)) (range204 z hz) (range1805 z hz)

theorem range1816 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1816 (u1816 z) :=
  Exact.Interval.add (Block014.row_sound (24 : Fin 128)) (range207 z hz) (range1807 z hz)

theorem range1817 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1817 (u1817 z) :=
  Exact.Interval.mul (Block014.row_sound (25 : Fin 128)) (range1806 z hz) (range1816 z hz)

theorem range1818 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1818 (u1818 z) :=
  Exact.Interval.mul (Block014.row_sound (26 : Fin 128)) (range1808 z hz) (range1815 z hz)

theorem range1819 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1819 (u1819 z) :=
  Exact.Interval.neg (Block014.row_sound (27 : Fin 128)) (range1818 z hz)

theorem range1820 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1820 (u1820 z) :=
  Exact.Interval.add (Block014.row_sound (28 : Fin 128)) (range1817 z hz) (range1819 z hz)

theorem range1821 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1821 (u1821 z) :=
  Exact.Interval.add (Block014.row_sound (29 : Fin 128)) (range204 z hz) (range1304 z hz)

theorem range1822 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1822 (u1822 z) :=
  Exact.Interval.add (Block014.row_sound (30 : Fin 128)) (range207 z hz) (range1306 z hz)

theorem range1823 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1823 (u1823 z) :=
  Exact.Interval.mul (Block014.row_sound (31 : Fin 128)) (range1789 z hz) (range1822 z hz)

theorem range1824 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1824 (u1824 z) :=
  Exact.Interval.mul (Block014.row_sound (32 : Fin 128)) (range1790 z hz) (range1821 z hz)

theorem range1825 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1825 (u1825 z) :=
  Exact.Interval.neg (Block014.row_sound (33 : Fin 128)) (range1824 z hz)

theorem range1826 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1826 (u1826 z) :=
  Exact.Interval.add (Block014.row_sound (34 : Fin 128)) (range1823 z hz) (range1825 z hz)

theorem range1827 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1827 (u1827 z) :=
  Exact.Interval.add (Block014.row_sound (35 : Fin 128)) (range204 z hz) (range1233 z hz)

theorem range1828 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1828 (u1828 z) :=
  Exact.Interval.add (Block014.row_sound (36 : Fin 128)) (range207 z hz) (range1235 z hz)

theorem range1829 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1829 (u1829 z) :=
  Exact.Interval.mul (Block014.row_sound (37 : Fin 128)) (range1799 z hz) (range1828 z hz)

theorem range1830 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1830 (u1830 z) :=
  Exact.Interval.mul (Block014.row_sound (38 : Fin 128)) (range1800 z hz) (range1827 z hz)

theorem range1831 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1831 (u1831 z) :=
  Exact.Interval.neg (Block014.row_sound (39 : Fin 128)) (range1830 z hz)

theorem range1832 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1832 (u1832 z) :=
  Exact.Interval.add (Block014.row_sound (40 : Fin 128)) (range1829 z hz) (range1831 z hz)

theorem range1833 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1833 (u1833 z) :=
  Exact.Interval.add (Block014.row_sound (41 : Fin 128)) (range193 z hz) (range1807 z hz)

theorem range1834 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1834 (u1834 z) :=
  Exact.Interval.mul (Block014.row_sound (42 : Fin 128)) (range1806 z hz) (range1808 z hz)

theorem range1835 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1835 (u1835 z) :=
  Exact.Interval.mul (Block014.row_sound (43 : Fin 128)) (range1833 z hz) (range1806 z hz)

theorem range1836 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1836 (u1836 z) :=
  Exact.Interval.neg (Block014.row_sound (44 : Fin 128)) (range1835 z hz)

theorem range1837 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1837 (u1837 z) :=
  Exact.Interval.add (Block014.row_sound (45 : Fin 128)) (range1834 z hz) (range1836 z hz)

theorem range1838 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1838 (u1838 z) :=
  Exact.Interval.mul (Block014.row_sound (46 : Fin 128)) (range1833 z hz) (range1815 z hz)

theorem range1839 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1839 (u1839 z) :=
  Exact.Interval.neg (Block014.row_sound (47 : Fin 128)) (range1838 z hz)

theorem range1840 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1840 (u1840 z) :=
  Exact.Interval.add (Block014.row_sound (48 : Fin 128)) (range1817 z hz) (range1839 z hz)

theorem range1841 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1841 (u1841 z) :=
  Exact.Interval.add (Block014.row_sound (49 : Fin 128)) (range207 z hz) (range1782 z hz)

theorem range1842 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1842 (u1842 z) :=
  Exact.Interval.mul (Block014.row_sound (50 : Fin 128)) (range1664 z hz) (range1841 z hz)

theorem range1843 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1843 (u1843 z) :=
  Exact.Interval.mul (Block014.row_sound (51 : Fin 128)) (range1783 z hz) (range1821 z hz)

theorem range1844 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1844 (u1844 z) :=
  Exact.Interval.neg (Block014.row_sound (52 : Fin 128)) (range1843 z hz)

theorem range1845 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1845 (u1845 z) :=
  Exact.Interval.add (Block014.row_sound (53 : Fin 128)) (range1842 z hz) (range1844 z hz)

theorem range1846 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1846 (u1846 z) :=
  Exact.Interval.mul (Block014.row_sound (54 : Fin 128)) (range1243 z hz) (range1828 z hz)

theorem range1847 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1847 (u1847 z) :=
  Exact.Interval.mul (Block014.row_sound (55 : Fin 128)) (range1244 z hz) (range1827 z hz)

theorem range1848 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1848 (u1848 z) :=
  Exact.Interval.neg (Block014.row_sound (56 : Fin 128)) (range1847 z hz)

theorem range1849 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1849 (u1849 z) :=
  Exact.Interval.add (Block014.row_sound (57 : Fin 128)) (range1846 z hz) (range1848 z hz)

theorem range1850 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1850 (u1850 z) :=
  Exact.Interval.add (Block014.row_sound (58 : Fin 128)) (range204 z hz) (range1151 z hz)

theorem range1851 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1851 (u1851 z) :=
  Exact.Interval.add (Block014.row_sound (59 : Fin 128)) (range207 z hz) (range1253 z hz)

theorem range1852 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1852 (u1852 z) :=
  Exact.Interval.mul (Block014.row_sound (60 : Fin 128)) (range1747 z hz) (range1851 z hz)

theorem range1853 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1853 (u1853 z) :=
  Exact.Interval.mul (Block014.row_sound (61 : Fin 128)) (range1748 z hz) (range1850 z hz)

theorem range1854 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1854 (u1854 z) :=
  Exact.Interval.neg (Block014.row_sound (62 : Fin 128)) (range1853 z hz)

theorem range1855 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1855 (u1855 z) :=
  Exact.Interval.add (Block014.row_sound (63 : Fin 128)) (range1852 z hz) (range1854 z hz)

theorem range1856 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1856 (u1856 z) :=
  Exact.Interval.mul (Block014.row_sound (64 : Fin 128)) (range1759 z hz) (range1851 z hz)

theorem range1857 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1857 (u1857 z) :=
  Exact.Interval.mul (Block014.row_sound (65 : Fin 128)) (range1760 z hz) (range1850 z hz)

theorem range1858 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1858 (u1858 z) :=
  Exact.Interval.neg (Block014.row_sound (66 : Fin 128)) (range1857 z hz)

theorem range1859 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1859 (u1859 z) :=
  Exact.Interval.add (Block014.row_sound (67 : Fin 128)) (range1856 z hz) (range1858 z hz)

theorem range1860 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1860 (u1860 z) :=
  Exact.Interval.add (Block014.row_sound (68 : Fin 128)) (range204 z hz) (range1131 z hz)

theorem range1861 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1861 (u1861 z) :=
  Exact.Interval.add (Block014.row_sound (69 : Fin 128)) (range207 z hz) (range1161 z hz)

theorem range1862 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1862 (u1862 z) :=
  Exact.Interval.mul (Block014.row_sound (70 : Fin 128)) (range1769 z hz) (range1861 z hz)

theorem range1863 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1863 (u1863 z) :=
  Exact.Interval.mul (Block014.row_sound (71 : Fin 128)) (range1770 z hz) (range1860 z hz)

theorem range1864 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1864 (u1864 z) :=
  Exact.Interval.neg (Block014.row_sound (72 : Fin 128)) (range1863 z hz)

theorem range1865 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1865 (u1865 z) :=
  Exact.Interval.add (Block014.row_sound (73 : Fin 128)) (range1862 z hz) (range1864 z hz)

theorem range1866 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1866 (u1866 z) :=
  Exact.Interval.add (Block014.row_sound (74 : Fin 128)) (range294 z hz) (range1306 z hz)

theorem range1867 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1867 (u1867 z) :=
  Exact.Interval.mul (Block014.row_sound (75 : Fin 128)) (range1735 z hz) (range1790 z hz)

theorem range1868 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1868 (u1868 z) :=
  Exact.Interval.mul (Block014.row_sound (76 : Fin 128)) (range1866 z hz) (range1789 z hz)

theorem range1869 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1869 (u1869 z) :=
  Exact.Interval.neg (Block014.row_sound (77 : Fin 128)) (range1868 z hz)

theorem range1870 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1870 (u1870 z) :=
  Exact.Interval.add (Block014.row_sound (78 : Fin 128)) (range1867 z hz) (range1869 z hz)

theorem range1871 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1871 (u1871 z) :=
  Exact.Interval.mul (Block014.row_sound (79 : Fin 128)) (range1735 z hz) (range1822 z hz)

theorem range1872 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1872 (u1872 z) :=
  Exact.Interval.mul (Block014.row_sound (80 : Fin 128)) (range1866 z hz) (range1821 z hz)

theorem range1873 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1873 (u1873 z) :=
  Exact.Interval.neg (Block014.row_sound (81 : Fin 128)) (range1872 z hz)

theorem range1874 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1874 (u1874 z) :=
  Exact.Interval.add (Block014.row_sound (82 : Fin 128)) (range1871 z hz) (range1873 z hz)

theorem range1875 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1875 (u1875 z) :=
  Exact.Interval.add (Block014.row_sound (83 : Fin 128)) (range207 z hz) (range1153 z hz)

theorem range1876 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1876 (u1876 z) :=
  Exact.Interval.mul (Block014.row_sound (84 : Fin 128)) (range1152 z hz) (range1875 z hz)

theorem range1877 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1877 (u1877 z) :=
  Exact.Interval.mul (Block014.row_sound (85 : Fin 128)) (range1154 z hz) (range1850 z hz)

theorem range1878 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1878 (u1878 z) :=
  Exact.Interval.neg (Block014.row_sound (86 : Fin 128)) (range1877 z hz)

theorem range1879 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1879 (u1879 z) :=
  Exact.Interval.add (Block014.row_sound (87 : Fin 128)) (range1876 z hz) (range1878 z hz)

theorem range1880 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1880 (u1880 z) :=
  Exact.Interval.neg (Block014.row_sound (88 : Fin 128)) (range204 z hz)

theorem range1881 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1881 (u1881 z) :=
  Exact.Interval.add (Block014.row_sound (89 : Fin 128)) (range189 z hz) (range1880 z hz)

theorem range1882 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1882 (u1882 z) :=
  Exact.Interval.neg (Block014.row_sound (90 : Fin 128)) (range207 z hz)

theorem range1883 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1883 (u1883 z) :=
  Exact.Interval.add (Block014.row_sound (91 : Fin 128)) (range201 z hz) (range1882 z hz)

theorem range1884 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1884 (u1884 z) :=
  Exact.Interval.add (Block014.row_sound (92 : Fin 128)) (range242 z hz) (range1880 z hz)

theorem range1885 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1885 (u1885 z) :=
  Exact.Interval.add (Block014.row_sound (93 : Fin 128)) (range294 z hz) (range1882 z hz)

theorem range1886 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1886 (u1886 z) :=
  Exact.Interval.mul (Block014.row_sound (94 : Fin 128)) (range1881 z hz) (range1885 z hz)

theorem range1887 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1887 (u1887 z) :=
  Exact.Interval.mul (Block014.row_sound (95 : Fin 128)) (range1883 z hz) (range1884 z hz)

theorem range1888 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1888 (u1888 z) :=
  Exact.Interval.neg (Block014.row_sound (96 : Fin 128)) (range1887 z hz)

theorem range1889 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1889 (u1889 z) :=
  Exact.Interval.add (Block014.row_sound (97 : Fin 128)) (range1886 z hz) (range1888 z hz)

theorem range1890 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1890 (u1890 z) :=
  Exact.Interval.add (Block014.row_sound (98 : Fin 128)) (range181 z hz) (range1880 z hz)

theorem range1891 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1891 (u1891 z) :=
  Exact.Interval.add (Block014.row_sound (99 : Fin 128)) (range185 z hz) (range1882 z hz)

theorem range1892 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1892 (u1892 z) :=
  Exact.Interval.mul (Block014.row_sound (100 : Fin 128)) (range1881 z hz) (range1891 z hz)

theorem range1893 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1893 (u1893 z) :=
  Exact.Interval.mul (Block014.row_sound (101 : Fin 128)) (range1883 z hz) (range1890 z hz)

theorem range1894 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1894 (u1894 z) :=
  Exact.Interval.neg (Block014.row_sound (102 : Fin 128)) (range1893 z hz)

theorem range1895 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1895 (u1895 z) :=
  Exact.Interval.add (Block014.row_sound (103 : Fin 128)) (range1892 z hz) (range1894 z hz)

theorem range1896 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1896 (u1896 z) :=
  Exact.Interval.add (Block014.row_sound (104 : Fin 128)) (range185 z hz) (range1306 z hz)

theorem range1897 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1897 (u1897 z) :=
  Exact.Interval.mul (Block014.row_sound (105 : Fin 128)) (range1735 z hz) (range1896 z hz)

theorem range1898 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1898 (u1898 z) :=
  Exact.Interval.mul (Block014.row_sound (106 : Fin 128)) (range1866 z hz) (range1741 z hz)

theorem range1899 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1899 (u1899 z) :=
  Exact.Interval.neg (Block014.row_sound (107 : Fin 128)) (range1898 z hz)

theorem range1900 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1900 (u1900 z) :=
  Exact.Interval.add (Block014.row_sound (108 : Fin 128)) (range1897 z hz) (range1899 z hz)

theorem range1901 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1901 (u1901 z) :=
  Exact.Interval.add (Block014.row_sound (109 : Fin 128)) (range185 z hz) (range1153 z hz)

theorem range1902 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1902 (u1902 z) :=
  Exact.Interval.mul (Block014.row_sound (110 : Fin 128)) (range1850 z hz) (range1901 z hz)

theorem range1903 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1903 (u1903 z) :=
  Exact.Interval.mul (Block014.row_sound (111 : Fin 128)) (range1875 z hz) (range1747 z hz)

theorem range1904 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1904 (u1904 z) :=
  Exact.Interval.neg (Block014.row_sound (112 : Fin 128)) (range1903 z hz)

theorem range1905 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1905 (u1905 z) :=
  Exact.Interval.add (Block014.row_sound (113 : Fin 128)) (range1902 z hz) (range1904 z hz)

theorem range1906 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1906 (u1906 z) :=
  Exact.Interval.mul (Block014.row_sound (114 : Fin 128)) (range1152 z hz) (range1901 z hz)

theorem range1907 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1907 (u1907 z) :=
  Exact.Interval.mul (Block014.row_sound (115 : Fin 128)) (range1154 z hz) (range1747 z hz)

theorem range1908 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1908 (u1908 z) :=
  Exact.Interval.neg (Block014.row_sound (116 : Fin 128)) (range1907 z hz)

theorem range1909 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1909 (u1909 z) :=
  Exact.Interval.add (Block014.row_sound (117 : Fin 128)) (range1906 z hz) (range1908 z hz)

theorem range1910 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1910 (u1910 z) :=
  Exact.Interval.add (Block014.row_sound (118 : Fin 128)) (range185 z hz) (range1235 z hz)

theorem range1911 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1911 (u1911 z) :=
  Exact.Interval.mul (Block014.row_sound (119 : Fin 128)) (range1827 z hz) (range1910 z hz)

theorem range1912 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1912 (u1912 z) :=
  Exact.Interval.mul (Block014.row_sound (120 : Fin 128)) (range1828 z hz) (range1799 z hz)

theorem range1913 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1913 (u1913 z) :=
  Exact.Interval.neg (Block014.row_sound (121 : Fin 128)) (range1912 z hz)

theorem range1914 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1914 (u1914 z) :=
  Exact.Interval.add (Block014.row_sound (122 : Fin 128)) (range1911 z hz) (range1913 z hz)

theorem range1915 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1915 (u1915 z) :=
  Exact.Interval.mul (Block014.row_sound (123 : Fin 128)) (range1243 z hz) (range1910 z hz)

theorem range1916 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1916 (u1916 z) :=
  Exact.Interval.add (Block014.row_sound (124 : Fin 128)) (range1915 z hz) (range1803 z hz)

theorem range1917 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1917 (u1917 z) :=
  Exact.Interval.add (Block014.row_sound (125 : Fin 128)) (range185 z hz) (range1253 z hz)

theorem range1918 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1918 (u1918 z) :=
  Exact.Interval.mul (Block014.row_sound (126 : Fin 128)) (range1850 z hz) (range1917 z hz)

theorem range1919 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1919 (u1919 z) :=
  Exact.Interval.mul (Block014.row_sound (127 : Fin 128)) (range1851 z hz) (range1747 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b1304 b1306 b1314 b1417 b1419 b1517 b1518 b1519 b1520 b1521 b1556 b1557 b1566 b1573 b1587 b1614 b166 b1664 b1665 b1684 b1686 b169 b1715 b1720 b1721 b176 b177 b1782 b1805 b1806 b1807 b1821 b1822 b1833 b1880 b1881 b1882 b189 b1890 b1918 b1919 b1920 b1921 b1922 b1923 b1924 b1925 b1926 b1927 b1928 b1929 b193 b1930 b1931 b1932 b1933 b1934 b1935 b1936 b1937 b1938 b1939 b1940 b1941 b1942 b1943 b1944 b1945 b1946 b1947 b1948 b1949 b1950 b1951 b1952 b1953 b1954 b1955 b1956 b1957 b1958 b1959 b196 b1960 b1961 b1962 b1963 b1964 b1965 b1966 b1967 b1968 b1969 b1970 b1971 b1972 b1973 b1974 b1975 b1976 b1977 b1978 b1979 b198 b1980 b1981 b1982 b1983 b1984 b1985 b1986 b1987 b1988 b1989 b1990 b1991 b1992 b1993 b1994 b1995 b1996 b1997 b1998 b1999 b200 b2000 b2001 b2002 b2003 b2004 b2005 b2006 b2007 b2008 b2009 b2010 b2011 b2012 b2013 b2014 b2015 b2016 b2017 b2018 b2019 b2020 b2021 b2022 b2023 b2024 b2025 b2026 b2027 b2028 b2029 b2030 b2031 b2032 b2033 b2034 b2035 b2036 b2037 b2038 b2039 b204 b2040 b2041 b2042 b2043 b2044 b2045 b2046 b2047 b207 b213 b215 b878 b880)
open DiskCovering.N27.Upper.Circuit (u1920 u1921 u1922 u1923 u1924 u1925 u1926 u1927 u1928 u1929 u1930 u1931 u1932 u1933 u1934 u1935 u1936 u1937 u1938 u1939 u1940 u1941 u1942 u1943 u1944 u1945 u1946 u1947 u1948 u1949 u1950 u1951 u1952 u1953 u1954 u1955 u1956 u1957 u1958 u1959 u1960 u1961 u1962 u1963 u1964 u1965 u1966 u1967 u1968 u1969 u1970 u1971 u1972 u1973 u1974 u1975 u1976 u1977 u1978 u1979 u1980 u1981 u1982 u1983 u1984 u1985 u1986 u1987 u1988 u1989 u1990 u1991 u1992 u1993 u1994 u1995 u1996 u1997 u1998 u1999 u2000 u2001 u2002 u2003 u2004 u2005 u2006 u2007 u2008 u2009 u2010 u2011 u2012 u2013 u2014 u2015 u2016 u2017 u2018 u2019 u2020 u2021 u2022 u2023 u2024 u2025 u2026 u2027 u2028 u2029 u2030 u2031 u2032 u2033 u2034 u2035 u2036 u2037 u2038 u2039 u2040 u2041 u2042 u2043 u2044 u2045 u2046 u2047)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block015

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .neg b1919 b1920,
  .add b1918 b1920 b1921,
  .add b196 b1782 b1922,
  .add b215 b1782 b1923,
  .mul b1566 b1923 b1924,
  .mul b1922 b1314 b1925,
  .neg b1925 b1926,
  .add b1924 b1926 b1927,
  .add b166 b1304 b1928,
  .add b169 b1782 b1929,
  .mul b1566 b1929 b1930,
  .mul b1922 b1928 b1931,
  .neg b1931 b1932,
  .add b1930 b1932 b1933,
  .add b166 b1517 b1934,
  .add b169 b1519 b1935,
  .mul b1518 b1935 b1936,
  .mul b1520 b1934 b1937,
  .neg b1937 b1938,
  .add b1936 b1938 b1939,
  .add b166 b1417 b1940,
  .add b169 b1419 b1941,
  .mul b1556 b1941 b1942,
  .mul b1715 b1940 b1943,
  .neg b1943 b1944,
  .add b1942 b1944 b1945,
  .mul b1557 b1940 b1946,
  .neg b1946 b1947,
  .add b1942 b1947 b1948,
  .add b169 b1306 b1949,
  .mul b1664 b1949 b1950,
  .mul b1665 b1928 b1951,
  .neg b1951 b1952,
  .add b1950 b1952 b1953,
  .add b213 b1782 b1954,
  .mul b1587 b1922 b1955,
  .mul b1954 b1566 b1956,
  .neg b1956 b1957,
  .add b1955 b1957 b1958,
  .mul b1587 b1929 b1959,
  .mul b1954 b1928 b1960,
  .neg b1960 b1961,
  .add b1959 b1961 b1962,
  .add b166 b1684 b1963,
  .add b169 b1686 b1964,
  .mul b1720 b1964 b1965,
  .mul b1721 b1963 b1966,
  .neg b1966 b1967,
  .add b1965 b1967 b1968,
  .add b200 b1686 b1969,
  .mul b1720 b1721 b1970,
  .mul b1969 b1720 b1971,
  .neg b1971 b1972,
  .add b1970 b1972 b1973,
  .mul b1969 b1963 b1974,
  .neg b1974 b1975,
  .add b1965 b1975 b1976,
  .add b169 b1573 b1977,
  .mul b1521 b1977 b1978,
  .mul b1614 b1934 b1979,
  .neg b1979 b1980,
  .add b1978 b1980 b1981,
  .mul b1821 b1665 b1982,
  .mul b1822 b1664 b1983,
  .neg b1983 b1984,
  .add b1982 b1984 b1985,
  .mul b1821 b1949 b1986,
  .mul b1822 b1928 b1987,
  .neg b1987 b1988,
  .add b1986 b1988 b1989,
  .add b193 b1882 b1990,
  .add b166 b1880 b1991,
  .add b169 b1882 b1992,
  .mul b1881 b1992 b1993,
  .mul b1990 b1991 b1994,
  .neg b1994 b1995,
  .add b1993 b1995 b1996,
  .add b204 b878 b1997,
  .add b207 b880 b1998,
  .add b189 b878 b1999,
  .add b193 b880 b2000,
  .mul b1997 b2000 b2001,
  .mul b1998 b1999 b2002,
  .neg b2002 b2003,
  .add b2001 b2003 b2004,
  .add b176 b878 b2005,
  .add b177 b880 b2006,
  .mul b1997 b2006 b2007,
  .mul b1998 b2005 b2008,
  .neg b2008 b2009,
  .add b2007 b2009 b2010,
  .add b176 b1880 b2011,
  .add b177 b1882 b2012,
  .mul b1881 b2012 b2013,
  .mul b1990 b2011 b2014,
  .neg b2014 b2015,
  .add b2013 b2015 b2016,
  .add b176 b1304 b2017,
  .add b177 b1782 b2018,
  .mul b1928 b2018 b2019,
  .mul b1929 b2017 b2020,
  .neg b2020 b2021,
  .add b2019 b2021 b2022,
  .mul b1587 b2018 b2023,
  .mul b1954 b2017 b2024,
  .neg b2024 b2025,
  .add b2023 b2025 b2026,
  .add b176 b1684 b2027,
  .add b177 b1686 b2028,
  .mul b1963 b2028 b2029,
  .mul b1964 b2027 b2030,
  .neg b2030 b2031,
  .add b2029 b2031 b2032,
  .add b198 b1882 b2033,
  .mul b1890 b1990 b2034,
  .mul b2033 b1881 b2035,
  .neg b2035 b2036,
  .add b2034 b2036 b2037,
  .mul b1890 b2012 b2038,
  .mul b2033 b2011 b2039,
  .neg b2039 b2040,
  .add b2038 b2040 b2041,
  .add b176 b1805 b2042,
  .add b177 b1807 b2043,
  .mul b1806 b2043 b2044,
  .mul b1833 b2042 b2045,
  .neg b2045 b2046,
  .add b2044 b2046 b2047]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block015

theorem range1920 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1920 (u1920 z) :=
  Exact.Interval.neg (Block015.row_sound (0 : Fin 128)) (range1919 z hz)

theorem range1921 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1921 (u1921 z) :=
  Exact.Interval.add (Block015.row_sound (1 : Fin 128)) (range1918 z hz) (range1920 z hz)

theorem range1922 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1922 (u1922 z) :=
  Exact.Interval.add (Block015.row_sound (2 : Fin 128)) (range196 z hz) (range1782 z hz)

theorem range1923 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1923 (u1923 z) :=
  Exact.Interval.add (Block015.row_sound (3 : Fin 128)) (range215 z hz) (range1782 z hz)

theorem range1924 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1924 (u1924 z) :=
  Exact.Interval.mul (Block015.row_sound (4 : Fin 128)) (range1566 z hz) (range1923 z hz)

theorem range1925 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1925 (u1925 z) :=
  Exact.Interval.mul (Block015.row_sound (5 : Fin 128)) (range1922 z hz) (range1314 z hz)

theorem range1926 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1926 (u1926 z) :=
  Exact.Interval.neg (Block015.row_sound (6 : Fin 128)) (range1925 z hz)

theorem range1927 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1927 (u1927 z) :=
  Exact.Interval.add (Block015.row_sound (7 : Fin 128)) (range1924 z hz) (range1926 z hz)

theorem range1928 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1928 (u1928 z) :=
  Exact.Interval.add (Block015.row_sound (8 : Fin 128)) (range166 z hz) (range1304 z hz)

theorem range1929 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1929 (u1929 z) :=
  Exact.Interval.add (Block015.row_sound (9 : Fin 128)) (range169 z hz) (range1782 z hz)

theorem range1930 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1930 (u1930 z) :=
  Exact.Interval.mul (Block015.row_sound (10 : Fin 128)) (range1566 z hz) (range1929 z hz)

theorem range1931 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1931 (u1931 z) :=
  Exact.Interval.mul (Block015.row_sound (11 : Fin 128)) (range1922 z hz) (range1928 z hz)

theorem range1932 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1932 (u1932 z) :=
  Exact.Interval.neg (Block015.row_sound (12 : Fin 128)) (range1931 z hz)

theorem range1933 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1933 (u1933 z) :=
  Exact.Interval.add (Block015.row_sound (13 : Fin 128)) (range1930 z hz) (range1932 z hz)

theorem range1934 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1934 (u1934 z) :=
  Exact.Interval.add (Block015.row_sound (14 : Fin 128)) (range166 z hz) (range1517 z hz)

theorem range1935 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1935 (u1935 z) :=
  Exact.Interval.add (Block015.row_sound (15 : Fin 128)) (range169 z hz) (range1519 z hz)

theorem range1936 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1936 (u1936 z) :=
  Exact.Interval.mul (Block015.row_sound (16 : Fin 128)) (range1518 z hz) (range1935 z hz)

theorem range1937 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1937 (u1937 z) :=
  Exact.Interval.mul (Block015.row_sound (17 : Fin 128)) (range1520 z hz) (range1934 z hz)

theorem range1938 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1938 (u1938 z) :=
  Exact.Interval.neg (Block015.row_sound (18 : Fin 128)) (range1937 z hz)

theorem range1939 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1939 (u1939 z) :=
  Exact.Interval.add (Block015.row_sound (19 : Fin 128)) (range1936 z hz) (range1938 z hz)

theorem range1940 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1940 (u1940 z) :=
  Exact.Interval.add (Block015.row_sound (20 : Fin 128)) (range166 z hz) (range1417 z hz)

theorem range1941 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1941 (u1941 z) :=
  Exact.Interval.add (Block015.row_sound (21 : Fin 128)) (range169 z hz) (range1419 z hz)

theorem range1942 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1942 (u1942 z) :=
  Exact.Interval.mul (Block015.row_sound (22 : Fin 128)) (range1556 z hz) (range1941 z hz)

theorem range1943 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1943 (u1943 z) :=
  Exact.Interval.mul (Block015.row_sound (23 : Fin 128)) (range1715 z hz) (range1940 z hz)

theorem range1944 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1944 (u1944 z) :=
  Exact.Interval.neg (Block015.row_sound (24 : Fin 128)) (range1943 z hz)

theorem range1945 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1945 (u1945 z) :=
  Exact.Interval.add (Block015.row_sound (25 : Fin 128)) (range1942 z hz) (range1944 z hz)

theorem range1946 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1946 (u1946 z) :=
  Exact.Interval.mul (Block015.row_sound (26 : Fin 128)) (range1557 z hz) (range1940 z hz)

theorem range1947 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1947 (u1947 z) :=
  Exact.Interval.neg (Block015.row_sound (27 : Fin 128)) (range1946 z hz)

theorem range1948 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1948 (u1948 z) :=
  Exact.Interval.add (Block015.row_sound (28 : Fin 128)) (range1942 z hz) (range1947 z hz)

theorem range1949 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1949 (u1949 z) :=
  Exact.Interval.add (Block015.row_sound (29 : Fin 128)) (range169 z hz) (range1306 z hz)

theorem range1950 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1950 (u1950 z) :=
  Exact.Interval.mul (Block015.row_sound (30 : Fin 128)) (range1664 z hz) (range1949 z hz)

theorem range1951 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1951 (u1951 z) :=
  Exact.Interval.mul (Block015.row_sound (31 : Fin 128)) (range1665 z hz) (range1928 z hz)

theorem range1952 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1952 (u1952 z) :=
  Exact.Interval.neg (Block015.row_sound (32 : Fin 128)) (range1951 z hz)

theorem range1953 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1953 (u1953 z) :=
  Exact.Interval.add (Block015.row_sound (33 : Fin 128)) (range1950 z hz) (range1952 z hz)

theorem range1954 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1954 (u1954 z) :=
  Exact.Interval.add (Block015.row_sound (34 : Fin 128)) (range213 z hz) (range1782 z hz)

theorem range1955 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1955 (u1955 z) :=
  Exact.Interval.mul (Block015.row_sound (35 : Fin 128)) (range1587 z hz) (range1922 z hz)

theorem range1956 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1956 (u1956 z) :=
  Exact.Interval.mul (Block015.row_sound (36 : Fin 128)) (range1954 z hz) (range1566 z hz)

theorem range1957 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1957 (u1957 z) :=
  Exact.Interval.neg (Block015.row_sound (37 : Fin 128)) (range1956 z hz)

theorem range1958 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1958 (u1958 z) :=
  Exact.Interval.add (Block015.row_sound (38 : Fin 128)) (range1955 z hz) (range1957 z hz)

theorem range1959 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1959 (u1959 z) :=
  Exact.Interval.mul (Block015.row_sound (39 : Fin 128)) (range1587 z hz) (range1929 z hz)

theorem range1960 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1960 (u1960 z) :=
  Exact.Interval.mul (Block015.row_sound (40 : Fin 128)) (range1954 z hz) (range1928 z hz)

theorem range1961 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1961 (u1961 z) :=
  Exact.Interval.neg (Block015.row_sound (41 : Fin 128)) (range1960 z hz)

theorem range1962 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1962 (u1962 z) :=
  Exact.Interval.add (Block015.row_sound (42 : Fin 128)) (range1959 z hz) (range1961 z hz)

theorem range1963 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1963 (u1963 z) :=
  Exact.Interval.add (Block015.row_sound (43 : Fin 128)) (range166 z hz) (range1684 z hz)

theorem range1964 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1964 (u1964 z) :=
  Exact.Interval.add (Block015.row_sound (44 : Fin 128)) (range169 z hz) (range1686 z hz)

theorem range1965 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1965 (u1965 z) :=
  Exact.Interval.mul (Block015.row_sound (45 : Fin 128)) (range1720 z hz) (range1964 z hz)

theorem range1966 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1966 (u1966 z) :=
  Exact.Interval.mul (Block015.row_sound (46 : Fin 128)) (range1721 z hz) (range1963 z hz)

theorem range1967 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1967 (u1967 z) :=
  Exact.Interval.neg (Block015.row_sound (47 : Fin 128)) (range1966 z hz)

theorem range1968 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1968 (u1968 z) :=
  Exact.Interval.add (Block015.row_sound (48 : Fin 128)) (range1965 z hz) (range1967 z hz)

theorem range1969 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1969 (u1969 z) :=
  Exact.Interval.add (Block015.row_sound (49 : Fin 128)) (range200 z hz) (range1686 z hz)

theorem range1970 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1970 (u1970 z) :=
  Exact.Interval.mul (Block015.row_sound (50 : Fin 128)) (range1720 z hz) (range1721 z hz)

theorem range1971 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1971 (u1971 z) :=
  Exact.Interval.mul (Block015.row_sound (51 : Fin 128)) (range1969 z hz) (range1720 z hz)

theorem range1972 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1972 (u1972 z) :=
  Exact.Interval.neg (Block015.row_sound (52 : Fin 128)) (range1971 z hz)

theorem range1973 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1973 (u1973 z) :=
  Exact.Interval.add (Block015.row_sound (53 : Fin 128)) (range1970 z hz) (range1972 z hz)

theorem range1974 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1974 (u1974 z) :=
  Exact.Interval.mul (Block015.row_sound (54 : Fin 128)) (range1969 z hz) (range1963 z hz)

theorem range1975 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1975 (u1975 z) :=
  Exact.Interval.neg (Block015.row_sound (55 : Fin 128)) (range1974 z hz)

theorem range1976 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1976 (u1976 z) :=
  Exact.Interval.add (Block015.row_sound (56 : Fin 128)) (range1965 z hz) (range1975 z hz)

theorem range1977 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1977 (u1977 z) :=
  Exact.Interval.add (Block015.row_sound (57 : Fin 128)) (range169 z hz) (range1573 z hz)

theorem range1978 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1978 (u1978 z) :=
  Exact.Interval.mul (Block015.row_sound (58 : Fin 128)) (range1521 z hz) (range1977 z hz)

theorem range1979 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1979 (u1979 z) :=
  Exact.Interval.mul (Block015.row_sound (59 : Fin 128)) (range1614 z hz) (range1934 z hz)

theorem range1980 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1980 (u1980 z) :=
  Exact.Interval.neg (Block015.row_sound (60 : Fin 128)) (range1979 z hz)

theorem range1981 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1981 (u1981 z) :=
  Exact.Interval.add (Block015.row_sound (61 : Fin 128)) (range1978 z hz) (range1980 z hz)

theorem range1982 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1982 (u1982 z) :=
  Exact.Interval.mul (Block015.row_sound (62 : Fin 128)) (range1821 z hz) (range1665 z hz)

theorem range1983 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1983 (u1983 z) :=
  Exact.Interval.mul (Block015.row_sound (63 : Fin 128)) (range1822 z hz) (range1664 z hz)

theorem range1984 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1984 (u1984 z) :=
  Exact.Interval.neg (Block015.row_sound (64 : Fin 128)) (range1983 z hz)

theorem range1985 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1985 (u1985 z) :=
  Exact.Interval.add (Block015.row_sound (65 : Fin 128)) (range1982 z hz) (range1984 z hz)

theorem range1986 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1986 (u1986 z) :=
  Exact.Interval.mul (Block015.row_sound (66 : Fin 128)) (range1821 z hz) (range1949 z hz)

theorem range1987 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1987 (u1987 z) :=
  Exact.Interval.mul (Block015.row_sound (67 : Fin 128)) (range1822 z hz) (range1928 z hz)

theorem range1988 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1988 (u1988 z) :=
  Exact.Interval.neg (Block015.row_sound (68 : Fin 128)) (range1987 z hz)

theorem range1989 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1989 (u1989 z) :=
  Exact.Interval.add (Block015.row_sound (69 : Fin 128)) (range1986 z hz) (range1988 z hz)

theorem range1990 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1990 (u1990 z) :=
  Exact.Interval.add (Block015.row_sound (70 : Fin 128)) (range193 z hz) (range1882 z hz)

theorem range1991 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1991 (u1991 z) :=
  Exact.Interval.add (Block015.row_sound (71 : Fin 128)) (range166 z hz) (range1880 z hz)

theorem range1992 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1992 (u1992 z) :=
  Exact.Interval.add (Block015.row_sound (72 : Fin 128)) (range169 z hz) (range1882 z hz)

theorem range1993 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1993 (u1993 z) :=
  Exact.Interval.mul (Block015.row_sound (73 : Fin 128)) (range1881 z hz) (range1992 z hz)

theorem range1994 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1994 (u1994 z) :=
  Exact.Interval.mul (Block015.row_sound (74 : Fin 128)) (range1990 z hz) (range1991 z hz)

theorem range1995 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1995 (u1995 z) :=
  Exact.Interval.neg (Block015.row_sound (75 : Fin 128)) (range1994 z hz)

theorem range1996 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1996 (u1996 z) :=
  Exact.Interval.add (Block015.row_sound (76 : Fin 128)) (range1993 z hz) (range1995 z hz)

theorem range1997 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1997 (u1997 z) :=
  Exact.Interval.add (Block015.row_sound (77 : Fin 128)) (range204 z hz) (range878 z hz)

theorem range1998 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1998 (u1998 z) :=
  Exact.Interval.add (Block015.row_sound (78 : Fin 128)) (range207 z hz) (range880 z hz)

theorem range1999 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1999 (u1999 z) :=
  Exact.Interval.add (Block015.row_sound (79 : Fin 128)) (range189 z hz) (range878 z hz)

theorem range2000 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2000 (u2000 z) :=
  Exact.Interval.add (Block015.row_sound (80 : Fin 128)) (range193 z hz) (range880 z hz)

theorem range2001 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2001 (u2001 z) :=
  Exact.Interval.mul (Block015.row_sound (81 : Fin 128)) (range1997 z hz) (range2000 z hz)

theorem range2002 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2002 (u2002 z) :=
  Exact.Interval.mul (Block015.row_sound (82 : Fin 128)) (range1998 z hz) (range1999 z hz)

theorem range2003 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2003 (u2003 z) :=
  Exact.Interval.neg (Block015.row_sound (83 : Fin 128)) (range2002 z hz)

theorem range2004 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2004 (u2004 z) :=
  Exact.Interval.add (Block015.row_sound (84 : Fin 128)) (range2001 z hz) (range2003 z hz)

theorem range2005 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2005 (u2005 z) :=
  Exact.Interval.add (Block015.row_sound (85 : Fin 128)) (range176 z hz) (range878 z hz)

theorem range2006 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2006 (u2006 z) :=
  Exact.Interval.add (Block015.row_sound (86 : Fin 128)) (range177 z hz) (range880 z hz)

theorem range2007 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2007 (u2007 z) :=
  Exact.Interval.mul (Block015.row_sound (87 : Fin 128)) (range1997 z hz) (range2006 z hz)

theorem range2008 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2008 (u2008 z) :=
  Exact.Interval.mul (Block015.row_sound (88 : Fin 128)) (range1998 z hz) (range2005 z hz)

theorem range2009 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2009 (u2009 z) :=
  Exact.Interval.neg (Block015.row_sound (89 : Fin 128)) (range2008 z hz)

theorem range2010 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2010 (u2010 z) :=
  Exact.Interval.add (Block015.row_sound (90 : Fin 128)) (range2007 z hz) (range2009 z hz)

theorem range2011 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2011 (u2011 z) :=
  Exact.Interval.add (Block015.row_sound (91 : Fin 128)) (range176 z hz) (range1880 z hz)

theorem range2012 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2012 (u2012 z) :=
  Exact.Interval.add (Block015.row_sound (92 : Fin 128)) (range177 z hz) (range1882 z hz)

theorem range2013 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2013 (u2013 z) :=
  Exact.Interval.mul (Block015.row_sound (93 : Fin 128)) (range1881 z hz) (range2012 z hz)

theorem range2014 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2014 (u2014 z) :=
  Exact.Interval.mul (Block015.row_sound (94 : Fin 128)) (range1990 z hz) (range2011 z hz)

theorem range2015 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2015 (u2015 z) :=
  Exact.Interval.neg (Block015.row_sound (95 : Fin 128)) (range2014 z hz)

theorem range2016 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2016 (u2016 z) :=
  Exact.Interval.add (Block015.row_sound (96 : Fin 128)) (range2013 z hz) (range2015 z hz)

theorem range2017 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2017 (u2017 z) :=
  Exact.Interval.add (Block015.row_sound (97 : Fin 128)) (range176 z hz) (range1304 z hz)

theorem range2018 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2018 (u2018 z) :=
  Exact.Interval.add (Block015.row_sound (98 : Fin 128)) (range177 z hz) (range1782 z hz)

theorem range2019 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2019 (u2019 z) :=
  Exact.Interval.mul (Block015.row_sound (99 : Fin 128)) (range1928 z hz) (range2018 z hz)

theorem range2020 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2020 (u2020 z) :=
  Exact.Interval.mul (Block015.row_sound (100 : Fin 128)) (range1929 z hz) (range2017 z hz)

theorem range2021 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2021 (u2021 z) :=
  Exact.Interval.neg (Block015.row_sound (101 : Fin 128)) (range2020 z hz)

theorem range2022 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2022 (u2022 z) :=
  Exact.Interval.add (Block015.row_sound (102 : Fin 128)) (range2019 z hz) (range2021 z hz)

theorem range2023 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2023 (u2023 z) :=
  Exact.Interval.mul (Block015.row_sound (103 : Fin 128)) (range1587 z hz) (range2018 z hz)

theorem range2024 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2024 (u2024 z) :=
  Exact.Interval.mul (Block015.row_sound (104 : Fin 128)) (range1954 z hz) (range2017 z hz)

theorem range2025 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2025 (u2025 z) :=
  Exact.Interval.neg (Block015.row_sound (105 : Fin 128)) (range2024 z hz)

theorem range2026 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2026 (u2026 z) :=
  Exact.Interval.add (Block015.row_sound (106 : Fin 128)) (range2023 z hz) (range2025 z hz)

theorem range2027 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2027 (u2027 z) :=
  Exact.Interval.add (Block015.row_sound (107 : Fin 128)) (range176 z hz) (range1684 z hz)

theorem range2028 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2028 (u2028 z) :=
  Exact.Interval.add (Block015.row_sound (108 : Fin 128)) (range177 z hz) (range1686 z hz)

theorem range2029 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2029 (u2029 z) :=
  Exact.Interval.mul (Block015.row_sound (109 : Fin 128)) (range1963 z hz) (range2028 z hz)

theorem range2030 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2030 (u2030 z) :=
  Exact.Interval.mul (Block015.row_sound (110 : Fin 128)) (range1964 z hz) (range2027 z hz)

theorem range2031 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2031 (u2031 z) :=
  Exact.Interval.neg (Block015.row_sound (111 : Fin 128)) (range2030 z hz)

theorem range2032 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2032 (u2032 z) :=
  Exact.Interval.add (Block015.row_sound (112 : Fin 128)) (range2029 z hz) (range2031 z hz)

theorem range2033 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2033 (u2033 z) :=
  Exact.Interval.add (Block015.row_sound (113 : Fin 128)) (range198 z hz) (range1882 z hz)

theorem range2034 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2034 (u2034 z) :=
  Exact.Interval.mul (Block015.row_sound (114 : Fin 128)) (range1890 z hz) (range1990 z hz)

theorem range2035 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2035 (u2035 z) :=
  Exact.Interval.mul (Block015.row_sound (115 : Fin 128)) (range2033 z hz) (range1881 z hz)

theorem range2036 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2036 (u2036 z) :=
  Exact.Interval.neg (Block015.row_sound (116 : Fin 128)) (range2035 z hz)

theorem range2037 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2037 (u2037 z) :=
  Exact.Interval.add (Block015.row_sound (117 : Fin 128)) (range2034 z hz) (range2036 z hz)

theorem range2038 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2038 (u2038 z) :=
  Exact.Interval.mul (Block015.row_sound (118 : Fin 128)) (range1890 z hz) (range2012 z hz)

theorem range2039 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2039 (u2039 z) :=
  Exact.Interval.mul (Block015.row_sound (119 : Fin 128)) (range2033 z hz) (range2011 z hz)

theorem range2040 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2040 (u2040 z) :=
  Exact.Interval.neg (Block015.row_sound (120 : Fin 128)) (range2039 z hz)

theorem range2041 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2041 (u2041 z) :=
  Exact.Interval.add (Block015.row_sound (121 : Fin 128)) (range2038 z hz) (range2040 z hz)

theorem range2042 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2042 (u2042 z) :=
  Exact.Interval.add (Block015.row_sound (122 : Fin 128)) (range176 z hz) (range1805 z hz)

theorem range2043 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2043 (u2043 z) :=
  Exact.Interval.add (Block015.row_sound (123 : Fin 128)) (range177 z hz) (range1807 z hz)

theorem range2044 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2044 (u2044 z) :=
  Exact.Interval.mul (Block015.row_sound (124 : Fin 128)) (range1806 z hz) (range2043 z hz)

theorem range2045 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2045 (u2045 z) :=
  Exact.Interval.mul (Block015.row_sound (125 : Fin 128)) (range1833 z hz) (range2042 z hz)

theorem range2046 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2046 (u2046 z) :=
  Exact.Interval.neg (Block015.row_sound (126 : Fin 128)) (range2045 z hz)

theorem range2047 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2047 (u2047 z) :=
  Exact.Interval.add (Block015.row_sound (127 : Fin 128)) (range2044 z hz) (range2046 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end
