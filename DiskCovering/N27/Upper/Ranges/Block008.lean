module

public import DiskCovering.N27.Upper.Ranges.Block007
meta import DiskCovering.N27.Upper.Ranges.Block007
public import DiskCovering.N27.Upper.RangeData.Block008
meta import DiskCovering.N27.Upper.RangeData.Block008

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block008

def rows : Array IntervalCheckRow.Row := #[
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
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block008

theorem range1024 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1024 (u1024 z) :=
  Interval.add (Block008.row_sound (0 : Fin 128)) (range238 z hz) (range1023 z hz)

theorem range1025 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1025 (u1025 z) :=
  Interval.add (Block008.row_sound (1 : Fin 128)) (range278 z hz) (range1021 z hz)

theorem range1026 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1026 (u1026 z) :=
  Interval.add (Block008.row_sound (2 : Fin 128)) (range280 z hz) (range1023 z hz)

theorem range1027 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1027 (u1027 z) :=
  Interval.mul (Block008.row_sound (3 : Fin 128)) (range1022 z hz) (range1026 z hz)

theorem range1028 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1028 (u1028 z) :=
  Interval.mul (Block008.row_sound (4 : Fin 128)) (range1024 z hz) (range1025 z hz)

theorem range1029 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1029 (u1029 z) :=
  Interval.neg (Block008.row_sound (5 : Fin 128)) (range1028 z hz)

theorem range1030 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1030 (u1030 z) :=
  Interval.add (Block008.row_sound (6 : Fin 128)) (range1027 z hz) (range1029 z hz)

theorem range1031 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1031 (u1031 z) :=
  Interval.add (Block008.row_sound (7 : Fin 128)) (range266 z hz) (range981 z hz)

theorem range1032 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1032 (u1032 z) :=
  Interval.neg (Block008.row_sound (8 : Fin 128)) (range280 z hz)

theorem range1033 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1033 (u1033 z) :=
  Interval.add (Block008.row_sound (9 : Fin 128)) (range289 z hz) (range1032 z hz)

theorem range1034 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1034 (u1034 z) :=
  Interval.add (Block008.row_sound (10 : Fin 128)) (range238 z hz) (range1032 z hz)

theorem range1035 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1035 (u1035 z) :=
  Interval.mul (Block008.row_sound (11 : Fin 128)) (range1031 z hz) (range1034 z hz)

theorem range1036 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1036 (u1036 z) :=
  Interval.mul (Block008.row_sound (12 : Fin 128)) (range1033 z hz) (range982 z hz)

theorem range1037 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1037 (u1037 z) :=
  Interval.neg (Block008.row_sound (13 : Fin 128)) (range1036 z hz)

theorem range1038 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1038 (u1038 z) :=
  Interval.add (Block008.row_sound (14 : Fin 128)) (range1035 z hz) (range1037 z hz)

theorem range1039 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1039 (u1039 z) :=
  Interval.add (Block008.row_sound (15 : Fin 128)) (range273 z hz) (range981 z hz)

theorem range1040 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1040 (u1040 z) :=
  Interval.add (Block008.row_sound (16 : Fin 128)) (range276 z hz) (range1032 z hz)

theorem range1041 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1041 (u1041 z) :=
  Interval.mul (Block008.row_sound (17 : Fin 128)) (range982 z hz) (range1040 z hz)

theorem range1042 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1042 (u1042 z) :=
  Interval.mul (Block008.row_sound (18 : Fin 128)) (range1034 z hz) (range1039 z hz)

theorem range1043 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1043 (u1043 z) :=
  Interval.neg (Block008.row_sound (19 : Fin 128)) (range1042 z hz)

theorem range1044 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1044 (u1044 z) :=
  Interval.add (Block008.row_sound (20 : Fin 128)) (range1041 z hz) (range1043 z hz)

theorem range1045 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1045 (u1045 z) :=
  Interval.mul (Block008.row_sound (21 : Fin 128)) (range1031 z hz) (range1040 z hz)

theorem range1046 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1046 (u1046 z) :=
  Interval.mul (Block008.row_sound (22 : Fin 128)) (range1033 z hz) (range1039 z hz)

theorem range1047 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1047 (u1047 z) :=
  Interval.neg (Block008.row_sound (23 : Fin 128)) (range1046 z hz)

theorem range1048 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1048 (u1048 z) :=
  Interval.add (Block008.row_sound (24 : Fin 128)) (range1045 z hz) (range1047 z hz)

theorem range1049 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1049 (u1049 z) :=
  Interval.add (Block008.row_sound (25 : Fin 128)) (range273 z hz) (range1021 z hz)

theorem range1050 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1050 (u1050 z) :=
  Interval.add (Block008.row_sound (26 : Fin 128)) (range276 z hz) (range1023 z hz)

theorem range1051 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1051 (u1051 z) :=
  Interval.mul (Block008.row_sound (27 : Fin 128)) (range1022 z hz) (range1050 z hz)

theorem range1052 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1052 (u1052 z) :=
  Interval.mul (Block008.row_sound (28 : Fin 128)) (range1024 z hz) (range1049 z hz)

theorem range1053 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1053 (u1053 z) :=
  Interval.neg (Block008.row_sound (29 : Fin 128)) (range1052 z hz)

theorem range1054 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1054 (u1054 z) :=
  Interval.add (Block008.row_sound (30 : Fin 128)) (range1051 z hz) (range1053 z hz)

theorem range1055 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1055 (u1055 z) :=
  Interval.neg (Block008.row_sound (31 : Fin 128)) (range273 z hz)

theorem range1056 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1056 (u1056 z) :=
  Interval.add (Block008.row_sound (32 : Fin 128)) (range266 z hz) (range1055 z hz)

theorem range1057 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1057 (u1057 z) :=
  Interval.neg (Block008.row_sound (33 : Fin 128)) (range276 z hz)

theorem range1058 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1058 (u1058 z) :=
  Interval.add (Block008.row_sound (34 : Fin 128)) (range289 z hz) (range1057 z hz)

theorem range1059 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1059 (u1059 z) :=
  Interval.add (Block008.row_sound (35 : Fin 128)) (range235 z hz) (range1055 z hz)

theorem range1060 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1060 (u1060 z) :=
  Interval.add (Block008.row_sound (36 : Fin 128)) (range238 z hz) (range1057 z hz)

theorem range1061 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1061 (u1061 z) :=
  Interval.mul (Block008.row_sound (37 : Fin 128)) (range1056 z hz) (range1060 z hz)

theorem range1062 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1062 (u1062 z) :=
  Interval.mul (Block008.row_sound (38 : Fin 128)) (range1058 z hz) (range1059 z hz)

theorem range1063 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1063 (u1063 z) :=
  Interval.neg (Block008.row_sound (39 : Fin 128)) (range1062 z hz)

theorem range1064 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1064 (u1064 z) :=
  Interval.add (Block008.row_sound (40 : Fin 128)) (range1061 z hz) (range1063 z hz)

theorem range1065 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1065 (u1065 z) :=
  Interval.add (Block008.row_sound (41 : Fin 128)) (range270 z hz) (range1057 z hz)

theorem range1066 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1066 (u1066 z) :=
  Interval.mul (Block008.row_sound (42 : Fin 128)) (range1059 z hz) (range1065 z hz)

theorem range1067 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1067 (u1067 z) :=
  Interval.mul (Block008.row_sound (43 : Fin 128)) (range1060 z hz) (range1056 z hz)

theorem range1068 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1068 (u1068 z) :=
  Interval.neg (Block008.row_sound (44 : Fin 128)) (range1067 z hz)

theorem range1069 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1069 (u1069 z) :=
  Interval.add (Block008.row_sound (45 : Fin 128)) (range1066 z hz) (range1068 z hz)

theorem range1070 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1070 (u1070 z) :=
  Interval.mul (Block008.row_sound (46 : Fin 128)) (range1056 z hz) (range1065 z hz)

theorem range1071 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1071 (u1071 z) :=
  Interval.mul (Block008.row_sound (47 : Fin 128)) (range1058 z hz) (range1056 z hz)

theorem range1072 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1072 (u1072 z) :=
  Interval.neg (Block008.row_sound (48 : Fin 128)) (range1071 z hz)

theorem range1073 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1073 (u1073 z) :=
  Interval.add (Block008.row_sound (49 : Fin 128)) (range1070 z hz) (range1072 z hz)

theorem range1074 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1074 (u1074 z) :=
  Interval.add (Block008.row_sound (50 : Fin 128)) (range266 z hz) (range1021 z hz)

theorem range1075 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1075 (u1075 z) :=
  Interval.add (Block008.row_sound (51 : Fin 128)) (range270 z hz) (range1023 z hz)

theorem range1076 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1076 (u1076 z) :=
  Interval.mul (Block008.row_sound (52 : Fin 128)) (range1022 z hz) (range1075 z hz)

theorem range1077 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1077 (u1077 z) :=
  Interval.mul (Block008.row_sound (53 : Fin 128)) (range1024 z hz) (range1074 z hz)

theorem range1078 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1078 (u1078 z) :=
  Interval.neg (Block008.row_sound (54 : Fin 128)) (range1077 z hz)

theorem range1079 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1079 (u1079 z) :=
  Interval.add (Block008.row_sound (55 : Fin 128)) (range1076 z hz) (range1078 z hz)

theorem range1080 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1080 (u1080 z) :=
  Interval.neg (Block008.row_sound (56 : Fin 128)) (range270 z hz)

theorem range1081 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1081 (u1081 z) :=
  Interval.add (Block008.row_sound (57 : Fin 128)) (range289 z hz) (range1080 z hz)

theorem range1082 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1082 (u1082 z) :=
  Interval.add (Block008.row_sound (58 : Fin 128)) (range238 z hz) (range1080 z hz)

theorem range1083 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1083 (u1083 z) :=
  Interval.mul (Block008.row_sound (59 : Fin 128)) (range1074 z hz) (range1082 z hz)

theorem range1084 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1084 (u1084 z) :=
  Interval.mul (Block008.row_sound (60 : Fin 128)) (range1081 z hz) (range1022 z hz)

theorem range1085 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1085 (u1085 z) :=
  Interval.neg (Block008.row_sound (61 : Fin 128)) (range1084 z hz)

theorem range1086 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1086 (u1086 z) :=
  Interval.add (Block008.row_sound (62 : Fin 128)) (range1083 z hz) (range1085 z hz)

theorem range1087 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1087 (u1087 z) :=
  Interval.add (Block008.row_sound (63 : Fin 128)) (range258 z hz) (range1021 z hz)

theorem range1088 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1088 (u1088 z) :=
  Interval.add (Block008.row_sound (64 : Fin 128)) (range262 z hz) (range1080 z hz)

theorem range1089 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1089 (u1089 z) :=
  Interval.mul (Block008.row_sound (65 : Fin 128)) (range1022 z hz) (range1088 z hz)

theorem range1090 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1090 (u1090 z) :=
  Interval.mul (Block008.row_sound (66 : Fin 128)) (range1082 z hz) (range1087 z hz)

theorem range1091 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1091 (u1091 z) :=
  Interval.neg (Block008.row_sound (67 : Fin 128)) (range1090 z hz)

theorem range1092 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1092 (u1092 z) :=
  Interval.add (Block008.row_sound (68 : Fin 128)) (range1089 z hz) (range1091 z hz)

theorem range1093 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1093 (u1093 z) :=
  Interval.mul (Block008.row_sound (69 : Fin 128)) (range1074 z hz) (range1088 z hz)

theorem range1094 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1094 (u1094 z) :=
  Interval.mul (Block008.row_sound (70 : Fin 128)) (range1081 z hz) (range1087 z hz)

theorem range1095 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1095 (u1095 z) :=
  Interval.neg (Block008.row_sound (71 : Fin 128)) (range1094 z hz)

theorem range1096 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1096 (u1096 z) :=
  Interval.add (Block008.row_sound (72 : Fin 128)) (range1093 z hz) (range1095 z hz)

theorem range1097 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1097 (u1097 z) :=
  Interval.add (Block008.row_sound (73 : Fin 128)) (range262 z hz) (range1023 z hz)

theorem range1098 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1098 (u1098 z) :=
  Interval.mul (Block008.row_sound (74 : Fin 128)) (range1022 z hz) (range1097 z hz)

theorem range1099 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1099 (u1099 z) :=
  Interval.mul (Block008.row_sound (75 : Fin 128)) (range1024 z hz) (range1087 z hz)

theorem range1100 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1100 (u1100 z) :=
  Interval.neg (Block008.row_sound (76 : Fin 128)) (range1099 z hz)

theorem range1101 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1101 (u1101 z) :=
  Interval.add (Block008.row_sound (77 : Fin 128)) (range1098 z hz) (range1100 z hz)

theorem range1102 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1102 (u1102 z) :=
  Interval.add (Block008.row_sound (78 : Fin 128)) (range290 z hz) (range1023 z hz)

theorem range1103 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1103 (u1103 z) :=
  Interval.mul (Block008.row_sound (79 : Fin 128)) (range1087 z hz) (range1024 z hz)

theorem range1104 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1104 (u1104 z) :=
  Interval.mul (Block008.row_sound (80 : Fin 128)) (range1102 z hz) (range1022 z hz)

theorem range1105 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1105 (u1105 z) :=
  Interval.neg (Block008.row_sound (81 : Fin 128)) (range1104 z hz)

theorem range1106 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1106 (u1106 z) :=
  Interval.add (Block008.row_sound (82 : Fin 128)) (range1103 z hz) (range1105 z hz)

theorem range1107 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1107 (u1107 z) :=
  Interval.mul (Block008.row_sound (83 : Fin 128)) (range1087 z hz) (range1097 z hz)

theorem range1108 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1108 (u1108 z) :=
  Interval.mul (Block008.row_sound (84 : Fin 128)) (range1102 z hz) (range1087 z hz)

theorem range1109 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1109 (u1109 z) :=
  Interval.neg (Block008.row_sound (85 : Fin 128)) (range1108 z hz)

theorem range1110 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1110 (u1110 z) :=
  Interval.add (Block008.row_sound (86 : Fin 128)) (range1107 z hz) (range1109 z hz)

theorem range1111 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1111 (u1111 z) :=
  Interval.neg (Block008.row_sound (87 : Fin 128)) (range258 z hz)

theorem range1112 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1112 (u1112 z) :=
  Interval.add (Block008.row_sound (88 : Fin 128)) (range235 z hz) (range1111 z hz)

theorem range1113 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1113 (u1113 z) :=
  Interval.neg (Block008.row_sound (89 : Fin 128)) (range290 z hz)

theorem range1114 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1114 (u1114 z) :=
  Interval.add (Block008.row_sound (90 : Fin 128)) (range238 z hz) (range1113 z hz)

theorem range1115 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1115 (u1115 z) :=
  Interval.add (Block008.row_sound (91 : Fin 128)) (range258 z hz) (range1111 z hz)

theorem range1116 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1116 (u1116 z) :=
  Interval.add (Block008.row_sound (92 : Fin 128)) (range262 z hz) (range1113 z hz)

theorem range1117 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1117 (u1117 z) :=
  Interval.mul (Block008.row_sound (93 : Fin 128)) (range1112 z hz) (range1116 z hz)

theorem range1118 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1118 (u1118 z) :=
  Interval.mul (Block008.row_sound (94 : Fin 128)) (range1114 z hz) (range1115 z hz)

theorem range1119 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1119 (u1119 z) :=
  Interval.neg (Block008.row_sound (95 : Fin 128)) (range1118 z hz)

theorem range1120 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1120 (u1120 z) :=
  Interval.add (Block008.row_sound (96 : Fin 128)) (range1117 z hz) (range1119 z hz)

theorem range1121 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1121 (u1121 z) :=
  Interval.add (Block008.row_sound (97 : Fin 128)) (range250 z hz) (range1111 z hz)

theorem range1122 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1122 (u1122 z) :=
  Interval.add (Block008.row_sound (98 : Fin 128)) (range292 z hz) (range1113 z hz)

theorem range1123 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1123 (u1123 z) :=
  Interval.mul (Block008.row_sound (99 : Fin 128)) (range1121 z hz) (range1114 z hz)

theorem range1124 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1124 (u1124 z) :=
  Interval.mul (Block008.row_sound (100 : Fin 128)) (range1122 z hz) (range1112 z hz)

theorem range1125 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1125 (u1125 z) :=
  Interval.neg (Block008.row_sound (101 : Fin 128)) (range1124 z hz)

theorem range1126 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1126 (u1126 z) :=
  Interval.add (Block008.row_sound (102 : Fin 128)) (range1123 z hz) (range1125 z hz)

theorem range1127 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1127 (u1127 z) :=
  Interval.mul (Block008.row_sound (103 : Fin 128)) (range1121 z hz) (range1116 z hz)

theorem range1128 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1128 (u1128 z) :=
  Interval.mul (Block008.row_sound (104 : Fin 128)) (range1122 z hz) (range1115 z hz)

theorem range1129 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1129 (u1129 z) :=
  Interval.neg (Block008.row_sound (105 : Fin 128)) (range1128 z hz)

theorem range1130 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1130 (u1130 z) :=
  Interval.add (Block008.row_sound (106 : Fin 128)) (range1127 z hz) (range1129 z hz)

theorem range1131 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1131 (u1131 z) :=
  Interval.neg (Block008.row_sound (107 : Fin 128)) (range250 z hz)

theorem range1132 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1132 (u1132 z) :=
  Interval.add (Block008.row_sound (108 : Fin 128)) (range235 z hz) (range1131 z hz)

theorem range1133 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1133 (u1133 z) :=
  Interval.neg (Block008.row_sound (109 : Fin 128)) (range292 z hz)

theorem range1134 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1134 (u1134 z) :=
  Interval.add (Block008.row_sound (110 : Fin 128)) (range238 z hz) (range1133 z hz)

theorem range1135 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1135 (u1135 z) :=
  Interval.add (Block008.row_sound (111 : Fin 128)) (range258 z hz) (range1131 z hz)

theorem range1136 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1136 (u1136 z) :=
  Interval.add (Block008.row_sound (112 : Fin 128)) (range262 z hz) (range1133 z hz)

theorem range1137 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1137 (u1137 z) :=
  Interval.mul (Block008.row_sound (113 : Fin 128)) (range1132 z hz) (range1136 z hz)

theorem range1138 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1138 (u1138 z) :=
  Interval.mul (Block008.row_sound (114 : Fin 128)) (range1134 z hz) (range1135 z hz)

theorem range1139 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1139 (u1139 z) :=
  Interval.neg (Block008.row_sound (115 : Fin 128)) (range1138 z hz)

theorem range1140 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1140 (u1140 z) :=
  Interval.add (Block008.row_sound (116 : Fin 128)) (range1137 z hz) (range1139 z hz)

theorem range1141 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1141 (u1141 z) :=
  Interval.add (Block008.row_sound (117 : Fin 128)) (range242 z hz) (range1131 z hz)

theorem range1142 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1142 (u1142 z) :=
  Interval.add (Block008.row_sound (118 : Fin 128)) (range294 z hz) (range1133 z hz)

theorem range1143 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1143 (u1143 z) :=
  Interval.mul (Block008.row_sound (119 : Fin 128)) (range1141 z hz) (range1134 z hz)

theorem range1144 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1144 (u1144 z) :=
  Interval.mul (Block008.row_sound (120 : Fin 128)) (range1142 z hz) (range1132 z hz)

theorem range1145 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1145 (u1145 z) :=
  Interval.neg (Block008.row_sound (121 : Fin 128)) (range1144 z hz)

theorem range1146 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1146 (u1146 z) :=
  Interval.add (Block008.row_sound (122 : Fin 128)) (range1143 z hz) (range1145 z hz)

theorem range1147 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1147 (u1147 z) :=
  Interval.mul (Block008.row_sound (123 : Fin 128)) (range1141 z hz) (range1136 z hz)

theorem range1148 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1148 (u1148 z) :=
  Interval.mul (Block008.row_sound (124 : Fin 128)) (range1142 z hz) (range1135 z hz)

theorem range1149 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1149 (u1149 z) :=
  Interval.neg (Block008.row_sound (125 : Fin 128)) (range1148 z hz)

theorem range1150 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1150 (u1150 z) :=
  Interval.add (Block008.row_sound (126 : Fin 128)) (range1147 z hz) (range1149 z hz)

theorem range1151 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1151 (u1151 z) :=
  Interval.neg (Block008.row_sound (127 : Fin 128)) (range242 z hz)

end DiskCovering.N27.Upper.Circuit
