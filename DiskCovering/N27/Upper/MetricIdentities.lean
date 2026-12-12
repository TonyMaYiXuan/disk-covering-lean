module

public import DiskCovering.N27.Upper.Binding

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace DiskCovering.N27.Upper.Circuit
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open scoped Exact.Interval.ArithmeticDAG


noncomputable section
open DiskCovering.N27.Upper.Configuration Root.Chart

theorem orient_toPlane (a b c : Point) :
    orient (toPlane a) (toPlane b) (toPlane c) =
      Real.sqrt 3*((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)) := by
  dsimp [orient,cross,vsub,toPlane]
  ring

theorem cross_toPlane (a b : Point) : cross (toPlane a) (toPlane b) =
    Real.sqrt 3*(a.1*b.2-a.2*b.1) := by
  dsimp [cross,toPlane]
  ring

theorem orientation_0_identity (z : Root.Vector) :
    u954 z = ((weightedAnchors z 8).1-(weightedAnchors z 7).1)*((weightedAnchors z 0).2-(weightedAnchors z 7).2)-((weightedAnchors z 8).2-(weightedAnchors z 7).2)*((weightedAnchors z 0).1-(weightedAnchors z 7).1) := by
  rw [← anchor7_binding z, ← anchor8_binding z, ← anchor0_binding z]
  simp only [u954, u953, u952, u951, u950, u949, u948, u947, u946, u945, sub_eq_add_neg, ]

theorem orientation_1_identity (z : Root.Vector) :
    u960 z = ((weightedAnchors z 0).1-(weightedAnchors z 7).1)*((weightedAnchors z 6).2-(weightedAnchors z 7).2)-((weightedAnchors z 0).2-(weightedAnchors z 7).2)*((weightedAnchors z 6).1-(weightedAnchors z 7).1) := by
  rw [← anchor7_binding z, ← anchor0_binding z, ← anchor6_binding z]
  simp only [u960, u959, u958, u957, u956, u955, u950, u949, u947, u945, sub_eq_add_neg, ]

theorem orientation_2_identity (z : Root.Vector) :
    u964 z = ((weightedAnchors z 8).1-(weightedAnchors z 7).1)*((weightedAnchors z 6).2-(weightedAnchors z 7).2)-((weightedAnchors z 8).2-(weightedAnchors z 7).2)*((weightedAnchors z 6).1-(weightedAnchors z 7).1) := by
  rw [← anchor7_binding z, ← anchor8_binding z, ← anchor6_binding z]
  simp only [u964, u963, u962, u961, u956, u955, u948, u947, u946, u945, sub_eq_add_neg, ]

theorem orientation_3_identity (z : Root.Vector) :
    u971 z = ((weightedAnchors z 0).1-(weightedAnchors z 8).1)*((weightedAnchors z 6).2-(weightedAnchors z 8).2)-((weightedAnchors z 0).2-(weightedAnchors z 8).2)*((weightedAnchors z 6).1-(weightedAnchors z 8).1) := by
  rw [← anchor8_binding z, ← anchor0_binding z, ← anchor6_binding z]
  simp only [u971, u970, u969, u968, u967, u966, u965, u955, u949, u945, sub_eq_add_neg, ]

theorem orientation_4_identity (z : Root.Vector) :
    u976 z = ((weightedAnchors z 9).1-(weightedAnchors z 8).1)*((weightedAnchors z 0).2-(weightedAnchors z 8).2)-((weightedAnchors z 9).2-(weightedAnchors z 8).2)*((weightedAnchors z 0).1-(weightedAnchors z 8).1) := by
  rw [← anchor8_binding z, ← anchor9_binding z, ← anchor0_binding z]
  simp only [u976, u975, u974, u973, u972, u966, u965, u955, u949, u945, sub_eq_add_neg, ]

theorem orientation_5_identity (z : Root.Vector) :
    u980 z = ((weightedAnchors z 9).1-(weightedAnchors z 8).1)*((weightedAnchors z 6).2-(weightedAnchors z 8).2)-((weightedAnchors z 9).2-(weightedAnchors z 8).2)*((weightedAnchors z 6).1-(weightedAnchors z 8).1) := by
  rw [← anchor8_binding z, ← anchor9_binding z, ← anchor6_binding z]
  simp only [u980, u979, u978, u977, u972, u967, u965, u955, u945, sub_eq_add_neg, ]

theorem orientation_6_identity (z : Root.Vector) :
    u990 z = ((weightedAnchors z 0).1-(weightedAnchors z 9).1)*((weightedAnchors z 6).2-(weightedAnchors z 9).2)-((weightedAnchors z 0).2-(weightedAnchors z 9).2)*((weightedAnchors z 6).1-(weightedAnchors z 9).1) := by
  rw [← anchor9_binding z, ← anchor0_binding z, ← anchor6_binding z]
  simp only [u990, u989, u988, u987, u986, u985, u984, u983, u982, u981, sub_eq_add_neg, ]

theorem orientation_7_identity (z : Root.Vector) :
    u996 z = ((weightedAnchors z 10).1-(weightedAnchors z 9).1)*((weightedAnchors z 0).2-(weightedAnchors z 9).2)-((weightedAnchors z 10).2-(weightedAnchors z 9).2)*((weightedAnchors z 0).1-(weightedAnchors z 9).1) := by
  rw [← anchor9_binding z, ← anchor10_binding z, ← anchor0_binding z]
  simp only [u996, u995, u994, u993, u992, u991, u984, u983, u982, u981, sub_eq_add_neg, ]

theorem orientation_8_identity (z : Root.Vector) :
    u1000 z = ((weightedAnchors z 10).1-(weightedAnchors z 9).1)*((weightedAnchors z 6).2-(weightedAnchors z 9).2)-((weightedAnchors z 10).2-(weightedAnchors z 9).2)*((weightedAnchors z 6).1-(weightedAnchors z 9).1) := by
  rw [← anchor9_binding z, ← anchor10_binding z, ← anchor6_binding z]
  simp only [u1000, u999, u998, u997, u992, u991, u986, u985, u983, u981, sub_eq_add_neg, ]

theorem orientation_9_identity (z : Root.Vector) :
    u1010 z = ((weightedAnchors z 0).1-(weightedAnchors z 10).1)*((weightedAnchors z 6).2-(weightedAnchors z 10).2)-((weightedAnchors z 0).2-(weightedAnchors z 10).2)*((weightedAnchors z 6).1-(weightedAnchors z 10).1) := by
  rw [← anchor10_binding z, ← anchor0_binding z, ← anchor6_binding z]
  simp only [u1010, u1009, u1008, u1007, u1006, u1005, u1004, u1003, u1002, u1001, sub_eq_add_neg, ]

theorem orientation_10_identity (z : Root.Vector) :
    u1016 z = ((weightedAnchors z 11).1-(weightedAnchors z 10).1)*((weightedAnchors z 0).2-(weightedAnchors z 10).2)-((weightedAnchors z 11).2-(weightedAnchors z 10).2)*((weightedAnchors z 0).1-(weightedAnchors z 10).1) := by
  rw [← anchor10_binding z, ← anchor11_binding z, ← anchor0_binding z]
  simp only [u1016, u1015, u1014, u1013, u1012, u1011, u1004, u1003, u1002, u1001, sub_eq_add_neg, ]

theorem orientation_11_identity (z : Root.Vector) :
    u1020 z = ((weightedAnchors z 11).1-(weightedAnchors z 10).1)*((weightedAnchors z 6).2-(weightedAnchors z 10).2)-((weightedAnchors z 11).2-(weightedAnchors z 10).2)*((weightedAnchors z 6).1-(weightedAnchors z 10).1) := by
  rw [← anchor10_binding z, ← anchor11_binding z, ← anchor6_binding z]
  simp only [u1020, u1019, u1018, u1017, u1012, u1011, u1006, u1005, u1003, u1001, sub_eq_add_neg, ]

theorem orientation_12_identity (z : Root.Vector) :
    u1030 z = ((weightedAnchors z 0).1-(weightedAnchors z 11).1)*((weightedAnchors z 6).2-(weightedAnchors z 11).2)-((weightedAnchors z 0).2-(weightedAnchors z 11).2)*((weightedAnchors z 6).1-(weightedAnchors z 11).1) := by
  rw [← anchor11_binding z, ← anchor0_binding z, ← anchor6_binding z]
  simp only [u1030, u1029, u1028, u1027, u1026, u1025, u1024, u1023, u1022, u1021, sub_eq_add_neg, ]

theorem orientation_13_identity (z : Root.Vector) :
    u1038 z = ((weightedAnchors z 11).1-(weightedAnchors z 6).1)*((weightedAnchors z 0).2-(weightedAnchors z 6).2)-((weightedAnchors z 11).2-(weightedAnchors z 6).2)*((weightedAnchors z 0).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor11_binding z, ← anchor0_binding z]
  simp only [u1038, u1037, u1036, u1035, u1034, u1033, u1032, u1031, u982, u981, sub_eq_add_neg, ]

theorem orientation_14_identity (z : Root.Vector) :
    u1044 z = ((weightedAnchors z 0).1-(weightedAnchors z 6).1)*((weightedAnchors z 5).2-(weightedAnchors z 6).2)-((weightedAnchors z 0).2-(weightedAnchors z 6).2)*((weightedAnchors z 5).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor0_binding z, ← anchor5_binding z]
  simp only [u1044, u1043, u1042, u1041, u1040, u1039, u1034, u1032, u982, u981, sub_eq_add_neg, ]

theorem orientation_15_identity (z : Root.Vector) :
    u1048 z = ((weightedAnchors z 11).1-(weightedAnchors z 6).1)*((weightedAnchors z 5).2-(weightedAnchors z 6).2)-((weightedAnchors z 11).2-(weightedAnchors z 6).2)*((weightedAnchors z 5).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor11_binding z, ← anchor5_binding z]
  simp only [u1048, u1047, u1046, u1045, u1040, u1039, u1033, u1032, u1031, u981, sub_eq_add_neg, ]

theorem orientation_16_identity (z : Root.Vector) :
    u1054 z = ((weightedAnchors z 0).1-(weightedAnchors z 11).1)*((weightedAnchors z 5).2-(weightedAnchors z 11).2)-((weightedAnchors z 0).2-(weightedAnchors z 11).2)*((weightedAnchors z 5).1-(weightedAnchors z 11).1) := by
  rw [← anchor11_binding z, ← anchor0_binding z, ← anchor5_binding z]
  simp only [u1054, u1053, u1052, u1051, u1050, u1049, u1024, u1023, u1022, u1021, sub_eq_add_neg, ]

theorem orientation_17_identity (z : Root.Vector) :
    u1064 z = ((weightedAnchors z 11).1-(weightedAnchors z 5).1)*((weightedAnchors z 0).2-(weightedAnchors z 5).2)-((weightedAnchors z 11).2-(weightedAnchors z 5).2)*((weightedAnchors z 0).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← anchor11_binding z, ← anchor0_binding z]
  simp only [u1064, u1063, u1062, u1061, u1060, u1059, u1058, u1057, u1056, u1055, sub_eq_add_neg, ]

theorem orientation_18_identity (z : Root.Vector) :
    u1069 z = ((weightedAnchors z 0).1-(weightedAnchors z 5).1)*((weightedAnchors z 4).2-(weightedAnchors z 5).2)-((weightedAnchors z 0).2-(weightedAnchors z 5).2)*((weightedAnchors z 4).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← anchor0_binding z, ← anchor4_binding z]
  simp only [u1069, u1068, u1067, u1066, u1065, u1060, u1059, u1057, u1056, u1055, sub_eq_add_neg, ]

theorem orientation_19_identity (z : Root.Vector) :
    u1073 z = ((weightedAnchors z 11).1-(weightedAnchors z 5).1)*((weightedAnchors z 4).2-(weightedAnchors z 5).2)-((weightedAnchors z 11).2-(weightedAnchors z 5).2)*((weightedAnchors z 4).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← anchor11_binding z, ← anchor4_binding z]
  simp only [u1073, u1072, u1071, u1070, u1065, u1058, u1057, u1056, u1055, sub_eq_add_neg, ]

theorem orientation_20_identity (z : Root.Vector) :
    u1079 z = ((weightedAnchors z 0).1-(weightedAnchors z 11).1)*((weightedAnchors z 4).2-(weightedAnchors z 11).2)-((weightedAnchors z 0).2-(weightedAnchors z 11).2)*((weightedAnchors z 4).1-(weightedAnchors z 11).1) := by
  rw [← anchor11_binding z, ← anchor0_binding z, ← anchor4_binding z]
  simp only [u1079, u1078, u1077, u1076, u1075, u1074, u1024, u1023, u1022, u1021, sub_eq_add_neg, ]

theorem orientation_21_identity (z : Root.Vector) :
    u1086 z = ((weightedAnchors z 11).1-(weightedAnchors z 4).1)*((weightedAnchors z 0).2-(weightedAnchors z 4).2)-((weightedAnchors z 11).2-(weightedAnchors z 4).2)*((weightedAnchors z 0).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← anchor11_binding z, ← anchor0_binding z]
  simp only [u1086, u1085, u1084, u1083, u1082, u1081, u1080, u1074, u1022, u1021, sub_eq_add_neg, ]

theorem orientation_22_identity (z : Root.Vector) :
    u1092 z = ((weightedAnchors z 0).1-(weightedAnchors z 4).1)*((weightedAnchors z 3).2-(weightedAnchors z 4).2)-((weightedAnchors z 0).2-(weightedAnchors z 4).2)*((weightedAnchors z 3).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← anchor0_binding z, ← anchor3_binding z]
  simp only [u1092, u1091, u1090, u1089, u1088, u1087, u1082, u1080, u1022, u1021, sub_eq_add_neg, ]

theorem orientation_23_identity (z : Root.Vector) :
    u1096 z = ((weightedAnchors z 11).1-(weightedAnchors z 4).1)*((weightedAnchors z 3).2-(weightedAnchors z 4).2)-((weightedAnchors z 11).2-(weightedAnchors z 4).2)*((weightedAnchors z 3).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← anchor11_binding z, ← anchor3_binding z]
  simp only [u1096, u1095, u1094, u1093, u1088, u1087, u1081, u1080, u1074, u1021, sub_eq_add_neg, ]

theorem orientation_24_identity (z : Root.Vector) :
    u1101 z = ((weightedAnchors z 0).1-(weightedAnchors z 11).1)*((weightedAnchors z 3).2-(weightedAnchors z 11).2)-((weightedAnchors z 0).2-(weightedAnchors z 11).2)*((weightedAnchors z 3).1-(weightedAnchors z 11).1) := by
  rw [← anchor11_binding z, ← anchor0_binding z, ← anchor3_binding z]
  simp only [u1101, u1100, u1099, u1098, u1097, u1087, u1024, u1023, u1022, u1021, sub_eq_add_neg, ]

theorem orientation_25_identity (z : Root.Vector) :
    u1106 z = ((weightedAnchors z 12).1-(weightedAnchors z 11).1)*((weightedAnchors z 0).2-(weightedAnchors z 11).2)-((weightedAnchors z 12).2-(weightedAnchors z 11).2)*((weightedAnchors z 0).1-(weightedAnchors z 11).1) := by
  rw [← anchor11_binding z, ← anchor12_binding z, ← anchor0_binding z]
  simp only [u1106, u1105, u1104, u1103, u1102, u1087, u1024, u1023, u1022, u1021, sub_eq_add_neg, ]

theorem orientation_26_identity (z : Root.Vector) :
    u1110 z = ((weightedAnchors z 12).1-(weightedAnchors z 11).1)*((weightedAnchors z 3).2-(weightedAnchors z 11).2)-((weightedAnchors z 12).2-(weightedAnchors z 11).2)*((weightedAnchors z 3).1-(weightedAnchors z 11).1) := by
  rw [← anchor11_binding z, ← anchor12_binding z, ← anchor3_binding z]
  simp only [u1110, u1109, u1108, u1107, u1102, u1097, u1087, u1023, u1021, sub_eq_add_neg, ]

theorem orientation_27_identity (z : Root.Vector) :
    u1120 z = ((weightedAnchors z 0).1-(weightedAnchors z 12).1)*((weightedAnchors z 3).2-(weightedAnchors z 12).2)-((weightedAnchors z 0).2-(weightedAnchors z 12).2)*((weightedAnchors z 3).1-(weightedAnchors z 12).1) := by
  rw [← anchor12_binding z, ← anchor0_binding z, ← anchor3_binding z]
  simp only [u1120, u1119, u1118, u1117, u1116, u1115, u1114, u1113, u1112, u1111, sub_eq_add_neg, ]

theorem orientation_28_identity (z : Root.Vector) :
    u1126 z = ((weightedAnchors z 13).1-(weightedAnchors z 12).1)*((weightedAnchors z 0).2-(weightedAnchors z 12).2)-((weightedAnchors z 13).2-(weightedAnchors z 12).2)*((weightedAnchors z 0).1-(weightedAnchors z 12).1) := by
  rw [← anchor12_binding z, ← anchor13_binding z, ← anchor0_binding z]
  simp only [u1126, u1125, u1124, u1123, u1122, u1121, u1114, u1113, u1112, u1111, sub_eq_add_neg, ]

theorem orientation_29_identity (z : Root.Vector) :
    u1130 z = ((weightedAnchors z 13).1-(weightedAnchors z 12).1)*((weightedAnchors z 3).2-(weightedAnchors z 12).2)-((weightedAnchors z 13).2-(weightedAnchors z 12).2)*((weightedAnchors z 3).1-(weightedAnchors z 12).1) := by
  rw [← anchor12_binding z, ← anchor13_binding z, ← anchor3_binding z]
  simp only [u1130, u1129, u1128, u1127, u1122, u1121, u1116, u1115, u1113, u1111, sub_eq_add_neg, ]

theorem orientation_30_identity (z : Root.Vector) :
    u1140 z = ((weightedAnchors z 0).1-(weightedAnchors z 13).1)*((weightedAnchors z 3).2-(weightedAnchors z 13).2)-((weightedAnchors z 0).2-(weightedAnchors z 13).2)*((weightedAnchors z 3).1-(weightedAnchors z 13).1) := by
  rw [← anchor13_binding z, ← anchor0_binding z, ← anchor3_binding z]
  simp only [u1140, u1139, u1138, u1137, u1136, u1135, u1134, u1133, u1132, u1131, sub_eq_add_neg, ]

theorem orientation_31_identity (z : Root.Vector) :
    u1146 z = ((weightedAnchors z 14).1-(weightedAnchors z 13).1)*((weightedAnchors z 0).2-(weightedAnchors z 13).2)-((weightedAnchors z 14).2-(weightedAnchors z 13).2)*((weightedAnchors z 0).1-(weightedAnchors z 13).1) := by
  rw [← anchor13_binding z, ← anchor14_binding z, ← anchor0_binding z]
  simp only [u1146, u1145, u1144, u1143, u1142, u1141, u1134, u1133, u1132, u1131, sub_eq_add_neg, ]

theorem orientation_32_identity (z : Root.Vector) :
    u1150 z = ((weightedAnchors z 14).1-(weightedAnchors z 13).1)*((weightedAnchors z 3).2-(weightedAnchors z 13).2)-((weightedAnchors z 14).2-(weightedAnchors z 13).2)*((weightedAnchors z 3).1-(weightedAnchors z 13).1) := by
  rw [← anchor13_binding z, ← anchor14_binding z, ← anchor3_binding z]
  simp only [u1150, u1149, u1148, u1147, u1142, u1141, u1136, u1135, u1133, u1131, sub_eq_add_neg, ]

theorem orientation_33_identity (z : Root.Vector) :
    u1160 z = ((weightedAnchors z 0).1-(weightedAnchors z 14).1)*((weightedAnchors z 3).2-(weightedAnchors z 14).2)-((weightedAnchors z 0).2-(weightedAnchors z 14).2)*((weightedAnchors z 3).1-(weightedAnchors z 14).1) := by
  rw [← anchor14_binding z, ← anchor0_binding z, ← anchor3_binding z]
  simp only [u1160, u1159, u1158, u1157, u1156, u1155, u1154, u1153, u1152, u1151, sub_eq_add_neg, ]

theorem orientation_34_identity (z : Root.Vector) :
    u1167 z = ((weightedAnchors z 3).1-(weightedAnchors z 2).1)*((weightedAnchors z 0).2-(weightedAnchors z 2).2)-((weightedAnchors z 3).2-(weightedAnchors z 2).2)*((weightedAnchors z 0).1-(weightedAnchors z 2).1) := by
  rw [← anchor2_binding z, ← anchor3_binding z, ← anchor0_binding z]
  simp only [u1167, u1166, u1165, u1164, u1163, u1162, u1161, u1135, u1132, u1131, sub_eq_add_neg, ]

theorem orientation_35_identity (z : Root.Vector) :
    u1172 z = ((weightedAnchors z 0).1-(weightedAnchors z 2).1)*((weightedAnchors z 1).2-(weightedAnchors z 2).2)-((weightedAnchors z 0).2-(weightedAnchors z 2).2)*((weightedAnchors z 1).1-(weightedAnchors z 2).1) := by
  rw [← anchor2_binding z, ← anchor0_binding z, ← anchor1_binding z]
  simp only [u1172, u1171, u1170, u1169, u1168, u1163, u1161, u1141, u1132, u1131, sub_eq_add_neg, ]

theorem orientation_36_identity (z : Root.Vector) :
    u1176 z = ((weightedAnchors z 3).1-(weightedAnchors z 2).1)*((weightedAnchors z 1).2-(weightedAnchors z 2).2)-((weightedAnchors z 3).2-(weightedAnchors z 2).2)*((weightedAnchors z 1).1-(weightedAnchors z 2).1) := by
  rw [← anchor2_binding z, ← anchor3_binding z, ← anchor1_binding z]
  simp only [u1176, u1175, u1174, u1173, u1168, u1162, u1161, u1141, u1135, u1131, sub_eq_add_neg, ]

theorem orientation_37_identity (z : Root.Vector) :
    u1184 z = ((weightedAnchors z 0).1-(weightedAnchors z 3).1)*((weightedAnchors z 1).2-(weightedAnchors z 3).2)-((weightedAnchors z 0).2-(weightedAnchors z 3).2)*((weightedAnchors z 1).1-(weightedAnchors z 3).1) := by
  rw [← anchor3_binding z, ← anchor0_binding z, ← anchor1_binding z]
  simp only [u1184, u1183, u1182, u1181, u1180, u1179, u1178, u1177, u1112, u1111, sub_eq_add_neg, ]

theorem orientation_38_identity (z : Root.Vector) :
    u1191 z = ((weightedAnchors z 11).1-(weightedAnchors z 3).1)*((weightedAnchors z 12).2-(weightedAnchors z 3).2)-((weightedAnchors z 11).2-(weightedAnchors z 3).2)*((weightedAnchors z 12).1-(weightedAnchors z 3).1) := by
  rw [← anchor3_binding z, ← anchor11_binding z, ← anchor12_binding z]
  simp only [u1191, u1190, u1189, u1188, u1187, u1186, u1185, u1177, u1115, u1111, sub_eq_add_neg, ]

theorem orientation_39_identity (z : Root.Vector) :
    u1197 z = ((weightedAnchors z 11).1-(weightedAnchors z 3).1)*((weightedCenters z 26).2-(weightedAnchors z 3).2)-((weightedAnchors z 11).2-(weightedAnchors z 3).2)*((weightedCenters z 26).1-(weightedAnchors z 3).1) := by
  rw [← anchor3_binding z, ← anchor11_binding z, ← center26_binding z]
  simp only [u1197, u1196, u1195, u1194, u1193, u1192, u1186, u1185, u1177, u1111, sub_eq_add_neg, ]

theorem orientation_40_identity (z : Root.Vector) :
    u1203 z = ((weightedAnchors z 12).1-(weightedAnchors z 11).1)*((weightedCenters z 26).2-(weightedAnchors z 11).2)-((weightedAnchors z 12).2-(weightedAnchors z 11).2)*((weightedCenters z 26).1-(weightedAnchors z 11).1) := by
  rw [← anchor11_binding z, ← anchor12_binding z, ← center26_binding z]
  simp only [u1203, u1202, u1201, u1200, u1199, u1198, u1102, u1087, u1023, u1021, sub_eq_add_neg, ]

theorem orientation_41_identity (z : Root.Vector) :
    u1208 z = ((weightedAnchors z 3).1-(weightedAnchors z 12).1)*((weightedCenters z 26).2-(weightedAnchors z 12).2)-((weightedAnchors z 3).2-(weightedAnchors z 12).2)*((weightedCenters z 26).1-(weightedAnchors z 12).1) := by
  rw [← anchor12_binding z, ← anchor3_binding z, ← center26_binding z]
  simp only [u1208, u1207, u1206, u1205, u1204, u1192, u1116, u1115, u1113, u1111, sub_eq_add_neg, ]

theorem orientation_42_identity (z : Root.Vector) :
    u1212 z = ((weightedAnchors z 13).1-(weightedAnchors z 12).1)*((weightedCenters z 26).2-(weightedAnchors z 12).2)-((weightedAnchors z 13).2-(weightedAnchors z 12).2)*((weightedCenters z 26).1-(weightedAnchors z 12).1) := by
  rw [← anchor12_binding z, ← anchor13_binding z, ← center26_binding z]
  simp only [u1212, u1211, u1210, u1209, u1204, u1192, u1122, u1121, u1113, u1111, sub_eq_add_neg, ]

theorem orientation_43_identity (z : Root.Vector) :
    u1218 z = ((weightedAnchors z 3).1-(weightedAnchors z 13).1)*((weightedCenters z 26).2-(weightedAnchors z 13).2)-((weightedAnchors z 3).2-(weightedAnchors z 13).2)*((weightedCenters z 26).1-(weightedAnchors z 13).1) := by
  rw [← anchor13_binding z, ← anchor3_binding z, ← center26_binding z]
  simp only [u1218, u1217, u1216, u1215, u1214, u1213, u1136, u1135, u1133, u1131, sub_eq_add_neg, ]

theorem orientation_44_identity (z : Root.Vector) :
    u1222 z = ((weightedAnchors z 14).1-(weightedAnchors z 13).1)*((weightedCenters z 26).2-(weightedAnchors z 13).2)-((weightedAnchors z 14).2-(weightedAnchors z 13).2)*((weightedCenters z 26).1-(weightedAnchors z 13).1) := by
  rw [← anchor13_binding z, ← anchor14_binding z, ← center26_binding z]
  simp only [u1222, u1221, u1220, u1219, u1214, u1213, u1142, u1141, u1133, u1131, sub_eq_add_neg, ]

theorem orientation_45_identity (z : Root.Vector) :
    u1228 z = ((weightedAnchors z 3).1-(weightedAnchors z 14).1)*((weightedCenters z 26).2-(weightedAnchors z 14).2)-((weightedAnchors z 3).2-(weightedAnchors z 14).2)*((weightedCenters z 26).1-(weightedAnchors z 14).1) := by
  rw [← anchor14_binding z, ← anchor3_binding z, ← center26_binding z]
  simp only [u1228, u1227, u1226, u1225, u1224, u1223, u1156, u1155, u1153, u1151, sub_eq_add_neg, ]

theorem orientation_46_identity (z : Root.Vector) :
    u1232 z = ((weightedAnchors z 0).1-(weightedAnchors z 14).1)*((weightedCenters z 26).2-(weightedAnchors z 14).2)-((weightedAnchors z 0).2-(weightedAnchors z 14).2)*((weightedCenters z 26).1-(weightedAnchors z 14).1) := by
  rw [← anchor14_binding z, ← anchor0_binding z, ← center26_binding z]
  simp only [u1232, u1231, u1230, u1229, u1224, u1223, u1154, u1153, u1152, u1151, sub_eq_add_neg, ]

theorem orientation_47_identity (z : Root.Vector) :
    u1242 z = ((weightedAnchors z 3).1-(weightedAnchors z 0).1)*((weightedCenters z 26).2-(weightedAnchors z 0).2)-((weightedAnchors z 3).2-(weightedAnchors z 0).2)*((weightedCenters z 26).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor3_binding z, ← center26_binding z]
  simp only [u1242, u1241, u1240, u1239, u1238, u1237, u1236, u1235, u1234, u1233, sub_eq_add_neg, ]

theorem orientation_48_identity (z : Root.Vector) :
    u1248 z = ((weightedAnchors z 1).1-(weightedAnchors z 0).1)*((weightedAnchors z 3).2-(weightedAnchors z 0).2)-((weightedAnchors z 1).2-(weightedAnchors z 0).2)*((weightedAnchors z 3).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor1_binding z, ← anchor3_binding z]
  simp only [u1248, u1247, u1246, u1245, u1244, u1243, u1236, u1235, u1234, u1233, sub_eq_add_neg, ]

theorem orientation_49_identity (z : Root.Vector) :
    u1252 z = ((weightedAnchors z 1).1-(weightedAnchors z 0).1)*((weightedCenters z 26).2-(weightedAnchors z 0).2)-((weightedAnchors z 1).2-(weightedAnchors z 0).2)*((weightedCenters z 26).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor1_binding z, ← center26_binding z]
  simp only [u1252, u1251, u1250, u1249, u1244, u1243, u1238, u1237, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_50_identity (z : Root.Vector) :
    u1259 z = ((weightedAnchors z 3).1-(weightedAnchors z 1).1)*((weightedCenters z 26).2-(weightedAnchors z 1).2)-((weightedAnchors z 3).2-(weightedAnchors z 1).2)*((weightedCenters z 26).1-(weightedAnchors z 1).1) := by
  rw [← anchor1_binding z, ← anchor3_binding z, ← center26_binding z]
  simp only [u1259, u1258, u1257, u1256, u1255, u1254, u1253, u1223, u1155, u1151, sub_eq_add_neg, ]

theorem orientation_51_identity (z : Root.Vector) :
    u1264 z = ((weightedAnchors z 4).1-(weightedAnchors z 3).1)*((weightedAnchors z 11).2-(weightedAnchors z 3).2)-((weightedAnchors z 4).2-(weightedAnchors z 3).2)*((weightedAnchors z 11).1-(weightedAnchors z 3).1) := by
  rw [← anchor3_binding z, ← anchor4_binding z, ← anchor11_binding z]
  simp only [u1264, u1263, u1262, u1261, u1260, u1186, u1185, u1177, u1111, sub_eq_add_neg, ]

theorem orientation_52_identity (z : Root.Vector) :
    u1267 z = ((weightedAnchors z 4).1-(weightedAnchors z 3).1)*((weightedCenters z 26).2-(weightedAnchors z 3).2)-((weightedAnchors z 4).2-(weightedAnchors z 3).2)*((weightedCenters z 26).1-(weightedAnchors z 3).1) := by
  rw [← anchor3_binding z, ← anchor4_binding z, ← center26_binding z]
  simp only [u1267, u1266, u1265, u1260, u1194, u1193, u1192, u1185, u1177, u1111, sub_eq_add_neg, ]

theorem orientation_53_identity (z : Root.Vector) :
    u1272 z = ((weightedAnchors z 11).1-(weightedAnchors z 4).1)*((weightedCenters z 26).2-(weightedAnchors z 4).2)-((weightedAnchors z 11).2-(weightedAnchors z 4).2)*((weightedCenters z 26).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← anchor11_binding z, ← center26_binding z]
  simp only [u1272, u1271, u1270, u1269, u1268, u1198, u1081, u1080, u1074, u1021, sub_eq_add_neg, ]

theorem orientation_54_identity (z : Root.Vector) :
    u1277 z = ((weightedAnchors z 5).1-(weightedAnchors z 4).1)*((weightedAnchors z 11).2-(weightedAnchors z 4).2)-((weightedAnchors z 5).2-(weightedAnchors z 4).2)*((weightedAnchors z 11).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← anchor5_binding z, ← anchor11_binding z]
  simp only [u1277, u1276, u1275, u1274, u1273, u1081, u1080, u1074, u1049, u1021, sub_eq_add_neg, ]

theorem orientation_55_identity (z : Root.Vector) :
    u1281 z = ((weightedAnchors z 5).1-(weightedAnchors z 4).1)*((weightedCenters z 26).2-(weightedAnchors z 4).2)-((weightedAnchors z 5).2-(weightedAnchors z 4).2)*((weightedCenters z 26).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← anchor5_binding z, ← center26_binding z]
  simp only [u1281, u1280, u1279, u1278, u1273, u1268, u1198, u1080, u1049, u1021, sub_eq_add_neg, ]

theorem orientation_56_identity (z : Root.Vector) :
    u1287 z = ((weightedAnchors z 11).1-(weightedAnchors z 5).1)*((weightedCenters z 26).2-(weightedAnchors z 5).2)-((weightedAnchors z 11).2-(weightedAnchors z 5).2)*((weightedCenters z 26).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← anchor11_binding z, ← center26_binding z]
  simp only [u1287, u1286, u1285, u1284, u1283, u1282, u1058, u1057, u1056, u1055, sub_eq_add_neg, ]

theorem orientation_57_identity (z : Root.Vector) :
    u1293 z = ((weightedAnchors z 6).1-(weightedAnchors z 5).1)*((weightedAnchors z 11).2-(weightedAnchors z 5).2)-((weightedAnchors z 6).2-(weightedAnchors z 5).2)*((weightedAnchors z 11).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← anchor6_binding z, ← anchor11_binding z]
  simp only [u1293, u1292, u1291, u1290, u1289, u1288, u1058, u1057, u1056, u1055, sub_eq_add_neg, ]

theorem orientation_58_identity (z : Root.Vector) :
    u1297 z = ((weightedAnchors z 6).1-(weightedAnchors z 5).1)*((weightedCenters z 26).2-(weightedAnchors z 5).2)-((weightedAnchors z 6).2-(weightedAnchors z 5).2)*((weightedCenters z 26).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← anchor6_binding z, ← center26_binding z]
  simp only [u1297, u1296, u1295, u1294, u1289, u1288, u1283, u1282, u1057, u1055, sub_eq_add_neg, ]

theorem orientation_59_identity (z : Root.Vector) :
    u1303 z = ((weightedAnchors z 11).1-(weightedAnchors z 6).1)*((weightedCenters z 26).2-(weightedAnchors z 6).2)-((weightedAnchors z 11).2-(weightedAnchors z 6).2)*((weightedCenters z 26).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor11_binding z, ← center26_binding z]
  simp only [u1303, u1302, u1301, u1300, u1299, u1298, u1033, u1032, u1031, u981, sub_eq_add_neg, ]

theorem orientation_60_identity (z : Root.Vector) :
    u1313 z = ((weightedAnchors z 6).1-(weightedCenters z 26).1)*((weightedAnchors z 11).2-(weightedCenters z 26).2)-((weightedAnchors z 6).2-(weightedCenters z 26).2)*((weightedAnchors z 11).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor6_binding z, ← anchor11_binding z]
  simp only [u1313, u1312, u1311, u1310, u1309, u1308, u1307, u1306, u1305, u1304, sub_eq_add_neg, ]

theorem orientation_61_identity (z : Root.Vector) :
    u1319 z = ((weightedAnchors z 6).1-(weightedCenters z 26).1)*((weightedCenters z 25).2-(weightedCenters z 26).2)-((weightedAnchors z 6).2-(weightedCenters z 26).2)*((weightedCenters z 25).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor6_binding z, ← center25_binding z]
  simp only [u1319, u1318, u1317, u1316, u1315, u1314, u1307, u1306, u1305, u1304, sub_eq_add_neg, ]

theorem orientation_62_identity (z : Root.Vector) :
    u1325 z = ((weightedAnchors z 11).1-(weightedAnchors z 6).1)*((weightedCenters z 25).2-(weightedAnchors z 6).2)-((weightedAnchors z 11).2-(weightedAnchors z 6).2)*((weightedCenters z 25).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor11_binding z, ← center25_binding z]
  simp only [u1325, u1324, u1323, u1322, u1321, u1320, u1033, u1032, u1031, u981, sub_eq_add_neg, ]

theorem orientation_63_identity (z : Root.Vector) :
    u1331 z = ((weightedCenters z 26).1-(weightedAnchors z 11).1)*((weightedCenters z 25).2-(weightedAnchors z 11).2)-((weightedCenters z 26).2-(weightedAnchors z 11).2)*((weightedCenters z 25).1-(weightedAnchors z 11).1) := by
  rw [← anchor11_binding z, ← center26_binding z, ← center25_binding z]
  simp only [u1331, u1330, u1329, u1328, u1327, u1326, u1199, u1198, u1023, u1021, sub_eq_add_neg, ]

theorem orientation_64_identity (z : Root.Vector) :
    u1335 z = ((weightedAnchors z 12).1-(weightedAnchors z 11).1)*((weightedCenters z 25).2-(weightedAnchors z 11).2)-((weightedAnchors z 12).2-(weightedAnchors z 11).2)*((weightedCenters z 25).1-(weightedAnchors z 11).1) := by
  rw [← anchor11_binding z, ← anchor12_binding z, ← center25_binding z]
  simp only [u1335, u1334, u1333, u1332, u1327, u1326, u1102, u1087, u1023, u1021, sub_eq_add_neg, ]

theorem orientation_65_identity (z : Root.Vector) :
    u1341 z = ((weightedCenters z 26).1-(weightedAnchors z 12).1)*((weightedCenters z 25).2-(weightedAnchors z 12).2)-((weightedCenters z 26).2-(weightedAnchors z 12).2)*((weightedCenters z 25).1-(weightedAnchors z 12).1) := by
  rw [← anchor12_binding z, ← center26_binding z, ← center25_binding z]
  simp only [u1341, u1340, u1339, u1338, u1337, u1336, u1204, u1192, u1113, u1111, sub_eq_add_neg, ]

theorem orientation_66_identity (z : Root.Vector) :
    u1346 z = ((weightedAnchors z 10).1-(weightedAnchors z 6).1)*((weightedAnchors z 11).2-(weightedAnchors z 6).2)-((weightedAnchors z 10).2-(weightedAnchors z 6).2)*((weightedAnchors z 11).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor10_binding z, ← anchor11_binding z]
  simp only [u1346, u1345, u1344, u1343, u1342, u1033, u1032, u1031, u991, u981, sub_eq_add_neg, ]

theorem orientation_67_identity (z : Root.Vector) :
    u1350 z = ((weightedAnchors z 10).1-(weightedAnchors z 6).1)*((weightedCenters z 25).2-(weightedAnchors z 6).2)-((weightedAnchors z 10).2-(weightedAnchors z 6).2)*((weightedCenters z 25).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor10_binding z, ← center25_binding z]
  simp only [u1350, u1349, u1348, u1347, u1342, u1321, u1320, u1032, u991, u981, sub_eq_add_neg, ]

theorem orientation_68_identity (z : Root.Vector) :
    u1356 z = ((weightedAnchors z 11).1-(weightedAnchors z 10).1)*((weightedCenters z 25).2-(weightedAnchors z 10).2)-((weightedAnchors z 11).2-(weightedAnchors z 10).2)*((weightedCenters z 25).1-(weightedAnchors z 10).1) := by
  rw [← anchor10_binding z, ← anchor11_binding z, ← center25_binding z]
  simp only [u1356, u1355, u1354, u1353, u1352, u1351, u1012, u1011, u1003, u1001, sub_eq_add_neg, ]

theorem orientation_69_identity (z : Root.Vector) :
    u1361 z = ((weightedAnchors z 9).1-(weightedAnchors z 6).1)*((weightedAnchors z 10).2-(weightedAnchors z 6).2)-((weightedAnchors z 9).2-(weightedAnchors z 6).2)*((weightedAnchors z 10).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor9_binding z, ← anchor10_binding z]
  simp only [u1361, u1360, u1359, u1358, u1357, u1342, u1032, u991, u985, u981, sub_eq_add_neg, ]

theorem orientation_70_identity (z : Root.Vector) :
    u1365 z = ((weightedAnchors z 9).1-(weightedAnchors z 6).1)*((weightedCenters z 25).2-(weightedAnchors z 6).2)-((weightedAnchors z 9).2-(weightedAnchors z 6).2)*((weightedCenters z 25).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor9_binding z, ← center25_binding z]
  simp only [u1365, u1364, u1363, u1362, u1357, u1321, u1320, u1032, u985, u981, sub_eq_add_neg, ]

theorem orientation_71_identity (z : Root.Vector) :
    u1370 z = ((weightedAnchors z 10).1-(weightedAnchors z 9).1)*((weightedCenters z 25).2-(weightedAnchors z 9).2)-((weightedAnchors z 10).2-(weightedAnchors z 9).2)*((weightedCenters z 25).1-(weightedAnchors z 9).1) := by
  rw [← anchor9_binding z, ← anchor10_binding z, ← center25_binding z]
  simp only [u1370, u1369, u1368, u1367, u1366, u1320, u992, u991, u983, u981, sub_eq_add_neg, ]

theorem orientation_72_identity (z : Root.Vector) :
    u1376 z = ((weightedAnchors z 8).1-(weightedAnchors z 6).1)*((weightedAnchors z 9).2-(weightedAnchors z 6).2)-((weightedAnchors z 8).2-(weightedAnchors z 6).2)*((weightedAnchors z 9).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor8_binding z, ← anchor9_binding z]
  simp only [u1376, u1375, u1374, u1373, u1372, u1371, u1357, u1032, u985, u981, sub_eq_add_neg, ]

theorem orientation_73_identity (z : Root.Vector) :
    u1380 z = ((weightedAnchors z 8).1-(weightedAnchors z 6).1)*((weightedCenters z 25).2-(weightedAnchors z 6).2)-((weightedAnchors z 8).2-(weightedAnchors z 6).2)*((weightedCenters z 25).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor8_binding z, ← center25_binding z]
  simp only [u1380, u1379, u1378, u1377, u1372, u1371, u1321, u1320, u1032, u981, sub_eq_add_neg, ]

theorem orientation_74_identity (z : Root.Vector) :
    u1386 z = ((weightedAnchors z 9).1-(weightedAnchors z 8).1)*((weightedCenters z 25).2-(weightedAnchors z 8).2)-((weightedAnchors z 9).2-(weightedAnchors z 8).2)*((weightedCenters z 25).1-(weightedAnchors z 8).1) := by
  rw [← anchor8_binding z, ← anchor9_binding z, ← center25_binding z]
  simp only [u1386, u1385, u1384, u1383, u1382, u1381, u972, u965, u955, u945, sub_eq_add_neg, ]

theorem orientation_75_identity (z : Root.Vector) :
    u1392 z = ((weightedAnchors z 5).1-(weightedCenters z 26).1)*((weightedAnchors z 6).2-(weightedCenters z 26).2)-((weightedAnchors z 5).2-(weightedCenters z 26).2)*((weightedAnchors z 6).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor5_binding z, ← anchor6_binding z]
  simp only [u1392, u1391, u1390, u1389, u1388, u1387, u1307, u1306, u1305, u1304, sub_eq_add_neg, ]

theorem orientation_76_identity (z : Root.Vector) :
    u1396 z = ((weightedAnchors z 5).1-(weightedCenters z 26).1)*((weightedCenters z 25).2-(weightedCenters z 26).2)-((weightedAnchors z 5).2-(weightedCenters z 26).2)*((weightedCenters z 25).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor5_binding z, ← center25_binding z]
  simp only [u1396, u1395, u1394, u1393, u1388, u1387, u1315, u1314, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_77_identity (z : Root.Vector) :
    u1402 z = ((weightedAnchors z 6).1-(weightedAnchors z 5).1)*((weightedCenters z 25).2-(weightedAnchors z 5).2)-((weightedAnchors z 6).2-(weightedAnchors z 5).2)*((weightedCenters z 25).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← anchor6_binding z, ← center25_binding z]
  simp only [u1402, u1401, u1400, u1399, u1398, u1397, u1289, u1288, u1057, u1055, sub_eq_add_neg, ]

theorem orientation_78_identity (z : Root.Vector) :
    u1407 z = ((weightedAnchors z 4).1-(weightedCenters z 26).1)*((weightedAnchors z 5).2-(weightedCenters z 26).2)-((weightedAnchors z 4).2-(weightedCenters z 26).2)*((weightedAnchors z 5).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor4_binding z, ← anchor5_binding z]
  simp only [u1407, u1406, u1405, u1404, u1403, u1388, u1387, u1308, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_79_identity (z : Root.Vector) :
    u1411 z = ((weightedAnchors z 4).1-(weightedCenters z 26).1)*((weightedCenters z 25).2-(weightedCenters z 26).2)-((weightedAnchors z 4).2-(weightedCenters z 26).2)*((weightedCenters z 25).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor4_binding z, ← center25_binding z]
  simp only [u1411, u1410, u1409, u1408, u1403, u1315, u1314, u1308, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_80_identity (z : Root.Vector) :
    u1416 z = ((weightedAnchors z 5).1-(weightedAnchors z 4).1)*((weightedCenters z 25).2-(weightedAnchors z 4).2)-((weightedAnchors z 5).2-(weightedAnchors z 4).2)*((weightedCenters z 25).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← anchor5_binding z, ← center25_binding z]
  simp only [u1416, u1415, u1414, u1413, u1412, u1326, u1273, u1080, u1049, u1021, sub_eq_add_neg, ]

theorem orientation_81_identity (z : Root.Vector) :
    u1426 z = ((weightedAnchors z 6).1-(weightedCenters z 25).1)*((weightedAnchors z 8).2-(weightedCenters z 25).2)-((weightedAnchors z 6).2-(weightedCenters z 25).2)*((weightedAnchors z 8).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← anchor6_binding z, ← anchor8_binding z]
  simp only [u1426, u1425, u1424, u1423, u1422, u1421, u1420, u1419, u1418, u1417, sub_eq_add_neg, ]

theorem orientation_82_identity (z : Root.Vector) :
    u1432 z = ((weightedAnchors z 6).1-(weightedCenters z 25).1)*((weightedCenters z 24).2-(weightedCenters z 25).2)-((weightedAnchors z 6).2-(weightedCenters z 25).2)*((weightedCenters z 24).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← anchor6_binding z, ← center24_binding z]
  simp only [u1432, u1431, u1430, u1429, u1428, u1427, u1420, u1419, u1418, u1417, sub_eq_add_neg, ]

theorem orientation_83_identity (z : Root.Vector) :
    u1438 z = ((weightedAnchors z 8).1-(weightedAnchors z 6).1)*((weightedCenters z 24).2-(weightedAnchors z 6).2)-((weightedAnchors z 8).2-(weightedAnchors z 6).2)*((weightedCenters z 24).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor8_binding z, ← center24_binding z]
  simp only [u1438, u1437, u1436, u1435, u1434, u1433, u1372, u1371, u1032, u981, sub_eq_add_neg, ]

theorem orientation_84_identity (z : Root.Vector) :
    u1444 z = ((weightedCenters z 25).1-(weightedAnchors z 8).1)*((weightedCenters z 24).2-(weightedAnchors z 8).2)-((weightedCenters z 25).2-(weightedAnchors z 8).2)*((weightedCenters z 24).1-(weightedAnchors z 8).1) := by
  rw [← anchor8_binding z, ← center25_binding z, ← center24_binding z]
  simp only [u1444, u1443, u1442, u1441, u1440, u1439, u1382, u1381, u965, u945, sub_eq_add_neg, ]

theorem orientation_85_identity (z : Root.Vector) :
    u1449 z = ((weightedAnchors z 7).1-(weightedAnchors z 6).1)*((weightedAnchors z 8).2-(weightedAnchors z 6).2)-((weightedAnchors z 7).2-(weightedAnchors z 6).2)*((weightedAnchors z 8).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor7_binding z, ← anchor8_binding z]
  simp only [u1449, u1448, u1447, u1446, u1445, u1372, u1371, u1032, u981, sub_eq_add_neg, ]

theorem orientation_86_identity (z : Root.Vector) :
    u1452 z = ((weightedAnchors z 7).1-(weightedAnchors z 6).1)*((weightedCenters z 24).2-(weightedAnchors z 6).2)-((weightedAnchors z 7).2-(weightedAnchors z 6).2)*((weightedCenters z 24).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor7_binding z, ← center24_binding z]
  simp only [u1452, u1451, u1450, u1445, u1435, u1434, u1433, u1371, u1032, u981, sub_eq_add_neg, ]

theorem orientation_87_identity (z : Root.Vector) :
    u1457 z = ((weightedAnchors z 8).1-(weightedAnchors z 7).1)*((weightedCenters z 24).2-(weightedAnchors z 7).2)-((weightedAnchors z 8).2-(weightedAnchors z 7).2)*((weightedCenters z 24).1-(weightedAnchors z 7).1) := by
  rw [← anchor7_binding z, ← anchor8_binding z, ← center24_binding z]
  simp only [u1457, u1456, u1455, u1454, u1453, u1439, u948, u947, u946, u945, sub_eq_add_neg, ]

theorem orientation_88_identity (z : Root.Vector) :
    u1461 z = ((weightedAnchors z 9).1-(weightedAnchors z 8).1)*((weightedCenters z 24).2-(weightedAnchors z 8).2)-((weightedAnchors z 9).2-(weightedAnchors z 8).2)*((weightedCenters z 24).1-(weightedAnchors z 8).1) := by
  rw [← anchor8_binding z, ← anchor9_binding z, ← center24_binding z]
  simp only [u1461, u1460, u1459, u1458, u1440, u1439, u972, u965, u955, u945, sub_eq_add_neg, ]

theorem orientation_89_identity (z : Root.Vector) :
    u1466 z = ((weightedCenters z 25).1-(weightedAnchors z 9).1)*((weightedCenters z 24).2-(weightedAnchors z 9).2)-((weightedCenters z 25).2-(weightedAnchors z 9).2)*((weightedCenters z 24).1-(weightedAnchors z 9).1) := by
  rw [← anchor9_binding z, ← center25_binding z, ← center24_binding z]
  simp only [u1466, u1465, u1464, u1463, u1462, u1433, u1366, u1320, u983, u981, sub_eq_add_neg, ]

theorem orientation_90_identity (z : Root.Vector) :
    u1470 z = ((weightedAnchors z 10).1-(weightedAnchors z 9).1)*((weightedCenters z 24).2-(weightedAnchors z 9).2)-((weightedAnchors z 10).2-(weightedAnchors z 9).2)*((weightedCenters z 24).1-(weightedAnchors z 9).1) := by
  rw [← anchor9_binding z, ← anchor10_binding z, ← center24_binding z]
  simp only [u1470, u1469, u1468, u1467, u1462, u1433, u992, u991, u983, u981, sub_eq_add_neg, ]

theorem orientation_91_identity (z : Root.Vector) :
    u1476 z = ((weightedCenters z 25).1-(weightedAnchors z 10).1)*((weightedCenters z 24).2-(weightedAnchors z 10).2)-((weightedCenters z 25).2-(weightedAnchors z 10).2)*((weightedCenters z 24).1-(weightedAnchors z 10).1) := by
  rw [← anchor10_binding z, ← center25_binding z, ← center24_binding z]
  simp only [u1476, u1475, u1474, u1473, u1472, u1471, u1352, u1351, u1003, u1001, sub_eq_add_neg, ]

theorem orientation_92_identity (z : Root.Vector) :
    u1480 z = ((weightedAnchors z 11).1-(weightedAnchors z 10).1)*((weightedCenters z 24).2-(weightedAnchors z 10).2)-((weightedAnchors z 11).2-(weightedAnchors z 10).2)*((weightedCenters z 24).1-(weightedAnchors z 10).1) := by
  rw [← anchor10_binding z, ← anchor11_binding z, ← center24_binding z]
  simp only [u1480, u1479, u1478, u1477, u1472, u1471, u1012, u1011, u1003, u1001, sub_eq_add_neg, ]

theorem orientation_93_identity (z : Root.Vector) :
    u1486 z = ((weightedCenters z 25).1-(weightedAnchors z 11).1)*((weightedCenters z 24).2-(weightedAnchors z 11).2)-((weightedCenters z 25).2-(weightedAnchors z 11).2)*((weightedCenters z 24).1-(weightedAnchors z 11).1) := by
  rw [← anchor11_binding z, ← center25_binding z, ← center24_binding z]
  simp only [u1486, u1485, u1484, u1483, u1482, u1481, u1327, u1326, u1023, u1021, sub_eq_add_neg, ]

theorem orientation_94_identity (z : Root.Vector) :
    u1492 z = ((weightedAnchors z 5).1-(weightedCenters z 25).1)*((weightedAnchors z 6).2-(weightedCenters z 25).2)-((weightedAnchors z 5).2-(weightedCenters z 25).2)*((weightedAnchors z 6).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← anchor5_binding z, ← anchor6_binding z]
  simp only [u1492, u1491, u1490, u1489, u1488, u1487, u1420, u1419, u1418, u1417, sub_eq_add_neg, ]

theorem orientation_95_identity (z : Root.Vector) :
    u1497 z = ((weightedAnchors z 5).1-(weightedCenters z 25).1)*((weightedCenters z 23).2-(weightedCenters z 25).2)-((weightedAnchors z 5).2-(weightedCenters z 25).2)*((weightedCenters z 23).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← anchor5_binding z, ← center23_binding z]
  simp only [u1497, u1496, u1495, u1494, u1493, u1488, u1487, u1427, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_96_identity (z : Root.Vector) :
    u1503 z = ((weightedAnchors z 6).1-(weightedAnchors z 5).1)*((weightedCenters z 23).2-(weightedAnchors z 5).2)-((weightedAnchors z 6).2-(weightedAnchors z 5).2)*((weightedCenters z 23).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← anchor6_binding z, ← center23_binding z]
  simp only [u1503, u1502, u1501, u1500, u1499, u1498, u1289, u1288, u1057, u1055, sub_eq_add_neg, ]

theorem orientation_97_identity (z : Root.Vector) :
    u1508 z = ((weightedCenters z 25).1-(weightedAnchors z 6).1)*((weightedCenters z 23).2-(weightedAnchors z 6).2)-((weightedCenters z 25).2-(weightedAnchors z 6).2)*((weightedCenters z 23).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← center25_binding z, ← center23_binding z]
  simp only [u1508, u1507, u1506, u1505, u1504, u1433, u1321, u1320, u1032, u981, sub_eq_add_neg, ]

theorem orientation_98_identity (z : Root.Vector) :
    u1512 z = ((weightedCenters z 24).1-(weightedAnchors z 6).1)*((weightedCenters z 25).2-(weightedAnchors z 6).2)-((weightedCenters z 24).2-(weightedAnchors z 6).2)*((weightedCenters z 25).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← center24_binding z, ← center25_binding z]
  simp only [u1512, u1511, u1510, u1509, u1434, u1433, u1321, u1320, u1032, u981, sub_eq_add_neg, ]

theorem orientation_99_identity (z : Root.Vector) :
    u1516 z = ((weightedCenters z 24).1-(weightedAnchors z 6).1)*((weightedCenters z 23).2-(weightedAnchors z 6).2)-((weightedCenters z 24).2-(weightedAnchors z 6).2)*((weightedCenters z 23).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← center24_binding z, ← center23_binding z]
  simp only [u1516, u1515, u1514, u1513, u1504, u1434, u1433, u1032, u981, sub_eq_add_neg, ]

theorem orientation_100_identity (z : Root.Vector) :
    u1526 z = ((weightedCenters z 25).1-(weightedCenters z 24).1)*((weightedCenters z 23).2-(weightedCenters z 24).2)-((weightedCenters z 25).2-(weightedCenters z 24).2)*((weightedCenters z 23).1-(weightedCenters z 24).1) := by
  rw [← center24_binding z, ← center25_binding z, ← center23_binding z]
  simp only [u1526, u1525, u1524, u1523, u1522, u1521, u1520, u1519, u1518, u1517, sub_eq_add_neg, ]

theorem orientation_101_identity (z : Root.Vector) :
    u1528 z = ((weightedAnchors z 7).1-(weightedAnchors z 6).1)*((weightedCenters z 23).2-(weightedAnchors z 6).2)-((weightedAnchors z 7).2-(weightedAnchors z 6).2)*((weightedCenters z 23).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor7_binding z, ← center23_binding z]
  simp only [u1528, u1527, u1504, u1451, u1450, u1445, u1433, u1371, u1032, u981, sub_eq_add_neg, ]

theorem orientation_102_identity (z : Root.Vector) :
    u1533 z = ((weightedCenters z 24).1-(weightedAnchors z 7).1)*((weightedCenters z 23).2-(weightedAnchors z 7).2)-((weightedCenters z 24).2-(weightedAnchors z 7).2)*((weightedCenters z 23).1-(weightedAnchors z 7).1) := by
  rw [← anchor7_binding z, ← center24_binding z, ← center23_binding z]
  simp only [u1533, u1532, u1531, u1530, u1529, u1453, u1439, u947, u945, sub_eq_add_neg, ]

theorem orientation_103_identity (z : Root.Vector) :
    u1535 z = ((weightedAnchors z 8).1-(weightedAnchors z 7).1)*((weightedCenters z 23).2-(weightedAnchors z 7).2)-((weightedAnchors z 8).2-(weightedAnchors z 7).2)*((weightedCenters z 23).1-(weightedAnchors z 7).1) := by
  rw [← anchor7_binding z, ← anchor8_binding z, ← center23_binding z]
  simp only [u1535, u1534, u1529, u1456, u1455, u1439, u948, u947, u946, u945, sub_eq_add_neg, ]

theorem orientation_104_identity (z : Root.Vector) :
    u1540 z = ((weightedCenters z 24).1-(weightedAnchors z 8).1)*((weightedCenters z 23).2-(weightedAnchors z 8).2)-((weightedCenters z 24).2-(weightedAnchors z 8).2)*((weightedCenters z 23).1-(weightedAnchors z 8).1) := by
  rw [← anchor8_binding z, ← center24_binding z, ← center23_binding z]
  simp only [u1540, u1539, u1538, u1537, u1536, u1440, u1439, u965, u945, sub_eq_add_neg, ]

theorem orientation_105_identity (z : Root.Vector) :
    u1546 z = ((weightedAnchors z 4).1-(weightedCenters z 25).1)*((weightedAnchors z 5).2-(weightedCenters z 25).2)-((weightedAnchors z 4).2-(weightedCenters z 25).2)*((weightedAnchors z 5).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← anchor4_binding z, ← anchor5_binding z]
  simp only [u1546, u1545, u1544, u1543, u1542, u1541, u1488, u1487, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_106_identity (z : Root.Vector) :
    u1550 z = ((weightedAnchors z 4).1-(weightedCenters z 25).1)*((weightedCenters z 23).2-(weightedCenters z 25).2)-((weightedAnchors z 4).2-(weightedCenters z 25).2)*((weightedCenters z 23).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← anchor4_binding z, ← center23_binding z]
  simp only [u1550, u1549, u1548, u1547, u1542, u1541, u1493, u1427, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_107_identity (z : Root.Vector) :
    u1555 z = ((weightedAnchors z 5).1-(weightedAnchors z 4).1)*((weightedCenters z 23).2-(weightedAnchors z 4).2)-((weightedAnchors z 5).2-(weightedAnchors z 4).2)*((weightedCenters z 23).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← anchor5_binding z, ← center23_binding z]
  simp only [u1555, u1554, u1553, u1552, u1551, u1481, u1273, u1080, u1049, u1021, sub_eq_add_neg, ]

theorem orientation_108_identity (z : Root.Vector) :
    u1561 z = ((weightedCenters z 26).1-(weightedCenters z 25).1)*((weightedAnchors z 4).2-(weightedCenters z 25).2)-((weightedCenters z 26).2-(weightedCenters z 25).2)*((weightedAnchors z 4).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← center26_binding z, ← anchor4_binding z]
  simp only [u1561, u1560, u1559, u1558, u1557, u1556, u1542, u1541, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_109_identity (z : Root.Vector) :
    u1565 z = ((weightedCenters z 26).1-(weightedCenters z 25).1)*((weightedCenters z 23).2-(weightedCenters z 25).2)-((weightedCenters z 26).2-(weightedCenters z 25).2)*((weightedCenters z 23).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← center26_binding z, ← center23_binding z]
  simp only [u1565, u1564, u1563, u1562, u1557, u1556, u1493, u1427, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_110_identity (z : Root.Vector) :
    u1571 z = ((weightedAnchors z 4).1-(weightedCenters z 26).1)*((weightedCenters z 23).2-(weightedCenters z 26).2)-((weightedAnchors z 4).2-(weightedCenters z 26).2)*((weightedCenters z 23).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor4_binding z, ← center23_binding z]
  simp only [u1571, u1570, u1569, u1568, u1567, u1566, u1403, u1308, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_111_identity (z : Root.Vector) :
    u1580 z = ((weightedCenters z 26).1-(weightedCenters z 23).1)*((weightedAnchors z 4).2-(weightedCenters z 23).2)-((weightedCenters z 26).2-(weightedCenters z 23).2)*((weightedAnchors z 4).1-(weightedCenters z 23).1) := by
  rw [← center23_binding z, ← center26_binding z, ← anchor4_binding z]
  simp only [u1580, u1579, u1578, u1577, u1576, u1575, u1574, u1573, u1572, u1517, sub_eq_add_neg, ]

theorem orientation_112_identity (z : Root.Vector) :
    u1586 z = ((weightedCenters z 26).1-(weightedCenters z 23).1)*((weightedCenters z 22).2-(weightedCenters z 23).2)-((weightedCenters z 26).2-(weightedCenters z 23).2)*((weightedCenters z 22).1-(weightedCenters z 23).1) := by
  rw [← center23_binding z, ← center26_binding z, ← center22_binding z]
  simp only [u1586, u1585, u1584, u1583, u1582, u1581, u1574, u1573, u1572, u1517, sub_eq_add_neg, ]

theorem orientation_113_identity (z : Root.Vector) :
    u1592 z = ((weightedAnchors z 4).1-(weightedCenters z 26).1)*((weightedCenters z 22).2-(weightedCenters z 26).2)-((weightedAnchors z 4).2-(weightedCenters z 26).2)*((weightedCenters z 22).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor4_binding z, ← center22_binding z]
  simp only [u1592, u1591, u1590, u1589, u1588, u1587, u1403, u1308, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_114_identity (z : Root.Vector) :
    u1598 z = ((weightedCenters z 23).1-(weightedAnchors z 4).1)*((weightedCenters z 22).2-(weightedAnchors z 4).2)-((weightedCenters z 23).2-(weightedAnchors z 4).2)*((weightedCenters z 22).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← center23_binding z, ← center22_binding z]
  simp only [u1598, u1597, u1596, u1595, u1594, u1593, u1551, u1481, u1080, u1021, sub_eq_add_neg, ]

theorem orientation_115_identity (z : Root.Vector) :
    u1603 z = ((weightedCenters z 25).1-(weightedCenters z 23).1)*((weightedCenters z 26).2-(weightedCenters z 23).2)-((weightedCenters z 25).2-(weightedCenters z 23).2)*((weightedCenters z 26).1-(weightedCenters z 23).1) := by
  rw [← center23_binding z, ← center25_binding z, ← center26_binding z]
  simp only [u1603, u1602, u1601, u1600, u1599, u1574, u1573, u1572, u1518, u1517, sub_eq_add_neg, ]

theorem orientation_116_identity (z : Root.Vector) :
    u1607 z = ((weightedCenters z 25).1-(weightedCenters z 23).1)*((weightedCenters z 22).2-(weightedCenters z 23).2)-((weightedCenters z 25).2-(weightedCenters z 23).2)*((weightedCenters z 22).1-(weightedCenters z 23).1) := by
  rw [← center23_binding z, ← center25_binding z, ← center22_binding z]
  simp only [u1607, u1606, u1605, u1604, u1599, u1582, u1581, u1573, u1518, u1517, sub_eq_add_neg, ]

theorem orientation_117_identity (z : Root.Vector) :
    u1613 z = ((weightedCenters z 26).1-(weightedCenters z 25).1)*((weightedCenters z 22).2-(weightedCenters z 25).2)-((weightedCenters z 26).2-(weightedCenters z 25).2)*((weightedCenters z 22).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← center26_binding z, ← center22_binding z]
  simp only [u1613, u1612, u1611, u1610, u1609, u1608, u1557, u1556, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_118_identity (z : Root.Vector) :
    u1618 z = ((weightedCenters z 24).1-(weightedCenters z 23).1)*((weightedCenters z 25).2-(weightedCenters z 23).2)-((weightedCenters z 24).2-(weightedCenters z 23).2)*((weightedCenters z 25).1-(weightedCenters z 23).1) := by
  rw [← center23_binding z, ← center24_binding z, ← center25_binding z]
  simp only [u1618, u1617, u1616, u1615, u1614, u1599, u1573, u1521, u1518, u1517, sub_eq_add_neg, ]

theorem orientation_119_identity (z : Root.Vector) :
    u1622 z = ((weightedCenters z 24).1-(weightedCenters z 23).1)*((weightedCenters z 22).2-(weightedCenters z 23).2)-((weightedCenters z 24).2-(weightedCenters z 23).2)*((weightedCenters z 22).1-(weightedCenters z 23).1) := by
  rw [← center23_binding z, ← center24_binding z, ← center22_binding z]
  simp only [u1622, u1621, u1620, u1619, u1614, u1582, u1581, u1573, u1521, u1517, sub_eq_add_neg, ]

theorem orientation_120_identity (z : Root.Vector) :
    u1627 z = ((weightedCenters z 25).1-(weightedCenters z 24).1)*((weightedCenters z 22).2-(weightedCenters z 24).2)-((weightedCenters z 25).2-(weightedCenters z 24).2)*((weightedCenters z 22).1-(weightedCenters z 24).1) := by
  rw [← center24_binding z, ← center25_binding z, ← center22_binding z]
  simp only [u1627, u1626, u1625, u1624, u1623, u1581, u1520, u1519, u1518, u1517, sub_eq_add_neg, ]

theorem orientation_121_identity (z : Root.Vector) :
    u1631 z = ((weightedAnchors z 5).1-(weightedAnchors z 4).1)*((weightedCenters z 22).2-(weightedAnchors z 4).2)-((weightedAnchors z 5).2-(weightedAnchors z 4).2)*((weightedCenters z 22).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← anchor5_binding z, ← center22_binding z]
  simp only [u1631, u1630, u1629, u1628, u1594, u1593, u1273, u1080, u1049, u1021, sub_eq_add_neg, ]

theorem orientation_122_identity (z : Root.Vector) :
    u1637 z = ((weightedCenters z 23).1-(weightedAnchors z 5).1)*((weightedCenters z 22).2-(weightedAnchors z 5).2)-((weightedCenters z 23).2-(weightedAnchors z 5).2)*((weightedCenters z 22).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← center23_binding z, ← center22_binding z]
  simp only [u1637, u1636, u1635, u1634, u1633, u1632, u1499, u1498, u1057, u1055, sub_eq_add_neg, ]

theorem orientation_123_identity (z : Root.Vector) :
    u1641 z = ((weightedAnchors z 6).1-(weightedAnchors z 5).1)*((weightedCenters z 22).2-(weightedAnchors z 5).2)-((weightedAnchors z 6).2-(weightedAnchors z 5).2)*((weightedCenters z 22).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← anchor6_binding z, ← center22_binding z]
  simp only [u1641, u1640, u1639, u1638, u1633, u1632, u1289, u1288, u1057, u1055, sub_eq_add_neg, ]

theorem orientation_124_identity (z : Root.Vector) :
    u1647 z = ((weightedCenters z 23).1-(weightedAnchors z 6).1)*((weightedCenters z 22).2-(weightedAnchors z 6).2)-((weightedCenters z 23).2-(weightedAnchors z 6).2)*((weightedCenters z 22).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← center23_binding z, ← center22_binding z]
  simp only [u1647, u1646, u1645, u1644, u1643, u1642, u1504, u1433, u1032, u981, sub_eq_add_neg, ]

theorem orientation_125_identity (z : Root.Vector) :
    u1651 z = ((weightedAnchors z 7).1-(weightedAnchors z 6).1)*((weightedCenters z 22).2-(weightedAnchors z 6).2)-((weightedAnchors z 7).2-(weightedAnchors z 6).2)*((weightedCenters z 22).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor7_binding z, ← center22_binding z]
  simp only [u1651, u1650, u1649, u1648, u1643, u1642, u1445, u1371, u1032, u981, sub_eq_add_neg, ]

theorem orientation_126_identity (z : Root.Vector) :
    u1657 z = ((weightedCenters z 23).1-(weightedAnchors z 7).1)*((weightedCenters z 22).2-(weightedAnchors z 7).2)-((weightedCenters z 23).2-(weightedAnchors z 7).2)*((weightedCenters z 22).1-(weightedAnchors z 7).1) := by
  rw [← anchor7_binding z, ← center23_binding z, ← center22_binding z]
  simp only [u1657, u1656, u1655, u1654, u1653, u1652, u1529, u1439, u947, u945, sub_eq_add_neg, ]

theorem orientation_127_identity (z : Root.Vector) :
    u1663 z = ((weightedAnchors z 3).1-(weightedCenters z 26).1)*((weightedAnchors z 4).2-(weightedCenters z 26).2)-((weightedAnchors z 3).2-(weightedCenters z 26).2)*((weightedAnchors z 4).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor3_binding z, ← anchor4_binding z]
  simp only [u1663, u1662, u1661, u1660, u1659, u1658, u1403, u1308, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_128_identity (z : Root.Vector) :
    u1669 z = ((weightedAnchors z 3).1-(weightedCenters z 26).1)*((weightedCenters z 21).2-(weightedCenters z 26).2)-((weightedAnchors z 3).2-(weightedCenters z 26).2)*((weightedCenters z 21).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor3_binding z, ← center21_binding z]
  simp only [u1669, u1668, u1667, u1666, u1665, u1664, u1659, u1658, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_129_identity (z : Root.Vector) :
    u1672 z = ((weightedAnchors z 4).1-(weightedAnchors z 3).1)*((weightedCenters z 21).2-(weightedAnchors z 3).2)-((weightedAnchors z 4).2-(weightedAnchors z 3).2)*((weightedCenters z 21).1-(weightedAnchors z 3).1) := by
  rw [← anchor3_binding z, ← anchor4_binding z, ← center21_binding z]
  simp only [u1672, u1671, u1670, u1266, u1265, u1260, u1192, u1185, u1177, u1111, sub_eq_add_neg, ]

theorem orientation_130_identity (z : Root.Vector) :
    u1677 z = ((weightedCenters z 26).1-(weightedAnchors z 4).1)*((weightedCenters z 21).2-(weightedAnchors z 4).2)-((weightedCenters z 26).2-(weightedAnchors z 4).2)*((weightedCenters z 21).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← center26_binding z, ← center21_binding z]
  simp only [u1677, u1676, u1675, u1674, u1673, u1268, u1198, u1080, u1021, sub_eq_add_neg, ]

theorem orientation_131_identity (z : Root.Vector) :
    u1681 z = ((weightedCenters z 22).1-(weightedAnchors z 4).1)*((weightedCenters z 26).2-(weightedAnchors z 4).2)-((weightedCenters z 22).2-(weightedAnchors z 4).2)*((weightedCenters z 26).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← center22_binding z, ← center26_binding z]
  simp only [u1681, u1680, u1679, u1678, u1594, u1593, u1268, u1198, u1080, u1021, sub_eq_add_neg, ]

theorem orientation_132_identity (z : Root.Vector) :
    u1683 z = ((weightedCenters z 22).1-(weightedAnchors z 4).1)*((weightedCenters z 21).2-(weightedAnchors z 4).2)-((weightedCenters z 22).2-(weightedAnchors z 4).2)*((weightedCenters z 21).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← center22_binding z, ← center21_binding z]
  simp only [u1683, u1682, u1680, u1679, u1673, u1594, u1593, u1198, u1080, u1021, sub_eq_add_neg, ]

theorem orientation_133_identity (z : Root.Vector) :
    u1692 z = ((weightedCenters z 26).1-(weightedCenters z 22).1)*((weightedCenters z 21).2-(weightedCenters z 22).2)-((weightedCenters z 26).2-(weightedCenters z 22).2)*((weightedCenters z 21).1-(weightedCenters z 22).1) := by
  rw [← center22_binding z, ← center26_binding z, ← center21_binding z]
  simp only [u1692, u1691, u1690, u1689, u1688, u1687, u1686, u1685, u1684, sub_eq_add_neg, ]

theorem orientation_134_identity (z : Root.Vector) :
    u1694 z = ((weightedAnchors z 5).1-(weightedAnchors z 4).1)*((weightedCenters z 21).2-(weightedAnchors z 4).2)-((weightedAnchors z 5).2-(weightedAnchors z 4).2)*((weightedCenters z 21).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← anchor5_binding z, ← center21_binding z]
  simp only [u1694, u1693, u1673, u1280, u1279, u1273, u1198, u1080, u1049, u1021, sub_eq_add_neg, ]

theorem orientation_135_identity (z : Root.Vector) :
    u1699 z = ((weightedCenters z 22).1-(weightedAnchors z 5).1)*((weightedCenters z 21).2-(weightedAnchors z 5).2)-((weightedCenters z 22).2-(weightedAnchors z 5).2)*((weightedCenters z 21).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← center22_binding z, ← center21_binding z]
  simp only [u1699, u1698, u1697, u1696, u1695, u1633, u1632, u1282, u1057, u1055, sub_eq_add_neg, ]

theorem orientation_136_identity (z : Root.Vector) :
    u1701 z = ((weightedAnchors z 6).1-(weightedAnchors z 5).1)*((weightedCenters z 21).2-(weightedAnchors z 5).2)-((weightedAnchors z 6).2-(weightedAnchors z 5).2)*((weightedCenters z 21).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← anchor6_binding z, ← center21_binding z]
  simp only [u1701, u1700, u1695, u1296, u1295, u1289, u1288, u1282, u1057, u1055, sub_eq_add_neg, ]

theorem orientation_137_identity (z : Root.Vector) :
    u1706 z = ((weightedCenters z 22).1-(weightedAnchors z 6).1)*((weightedCenters z 21).2-(weightedAnchors z 6).2)-((weightedCenters z 22).2-(weightedAnchors z 6).2)*((weightedCenters z 21).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← center22_binding z, ← center21_binding z]
  simp only [u1706, u1705, u1704, u1703, u1702, u1643, u1642, u1298, u1032, u981, sub_eq_add_neg, ]

theorem orientation_138_identity (z : Root.Vector) :
    u1712 z = ((weightedCenters z 25).1-(weightedCenters z 22).1)*((weightedCenters z 26).2-(weightedCenters z 22).2)-((weightedCenters z 25).2-(weightedCenters z 22).2)*((weightedCenters z 26).1-(weightedCenters z 22).1) := by
  rw [← center22_binding z, ← center25_binding z, ← center26_binding z]
  simp only [u1712, u1711, u1710, u1709, u1708, u1707, u1687, u1686, u1685, u1684, sub_eq_add_neg, ]

theorem orientation_139_identity (z : Root.Vector) :
    u1714 z = ((weightedCenters z 25).1-(weightedCenters z 22).1)*((weightedCenters z 21).2-(weightedCenters z 22).2)-((weightedCenters z 25).2-(weightedCenters z 22).2)*((weightedCenters z 21).1-(weightedCenters z 22).1) := by
  rw [← center22_binding z, ← center25_binding z, ← center21_binding z]
  simp only [u1714, u1713, u1711, u1710, u1708, u1707, u1688, u1686, u1685, u1684, sub_eq_add_neg, ]

theorem orientation_140_identity (z : Root.Vector) :
    u1719 z = ((weightedCenters z 26).1-(weightedCenters z 25).1)*((weightedCenters z 21).2-(weightedCenters z 25).2)-((weightedCenters z 26).2-(weightedCenters z 25).2)*((weightedCenters z 21).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← center26_binding z, ← center21_binding z]
  simp only [u1719, u1718, u1717, u1716, u1715, u1557, u1556, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_141_identity (z : Root.Vector) :
    u1725 z = ((weightedCenters z 24).1-(weightedCenters z 22).1)*((weightedCenters z 25).2-(weightedCenters z 22).2)-((weightedCenters z 24).2-(weightedCenters z 22).2)*((weightedCenters z 25).1-(weightedCenters z 22).1) := by
  rw [← center22_binding z, ← center24_binding z, ← center25_binding z]
  simp only [u1725, u1724, u1723, u1722, u1721, u1720, u1708, u1707, u1686, u1684, sub_eq_add_neg, ]

theorem orientation_142_identity (z : Root.Vector) :
    u1729 z = ((weightedCenters z 24).1-(weightedCenters z 22).1)*((weightedCenters z 21).2-(weightedCenters z 22).2)-((weightedCenters z 24).2-(weightedCenters z 22).2)*((weightedCenters z 21).1-(weightedCenters z 22).1) := by
  rw [← center22_binding z, ← center24_binding z, ← center21_binding z]
  simp only [u1729, u1728, u1727, u1726, u1721, u1720, u1688, u1686, u1685, u1684, sub_eq_add_neg, ]

theorem orientation_143_identity (z : Root.Vector) :
    u1734 z = ((weightedCenters z 25).1-(weightedCenters z 24).1)*((weightedCenters z 21).2-(weightedCenters z 24).2)-((weightedCenters z 25).2-(weightedCenters z 24).2)*((weightedCenters z 21).1-(weightedCenters z 24).1) := by
  rw [← center24_binding z, ← center25_binding z, ← center21_binding z]
  simp only [u1734, u1733, u1732, u1731, u1730, u1572, u1520, u1519, u1518, u1517, sub_eq_add_neg, ]

theorem orientation_144_identity (z : Root.Vector) :
    u1740 z = ((weightedAnchors z 1).1-(weightedCenters z 26).1)*((weightedAnchors z 3).2-(weightedCenters z 26).2)-((weightedAnchors z 1).2-(weightedCenters z 26).2)*((weightedAnchors z 3).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor1_binding z, ← anchor3_binding z]
  simp only [u1740, u1739, u1738, u1737, u1736, u1735, u1659, u1658, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_145_identity (z : Root.Vector) :
    u1746 z = ((weightedAnchors z 1).1-(weightedCenters z 26).1)*((weightedCenters z 20).2-(weightedCenters z 26).2)-((weightedAnchors z 1).2-(weightedCenters z 26).2)*((weightedCenters z 20).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor1_binding z, ← center20_binding z]
  simp only [u1746, u1745, u1744, u1743, u1742, u1741, u1736, u1735, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_146_identity (z : Root.Vector) :
    u1752 z = ((weightedAnchors z 3).1-(weightedAnchors z 1).1)*((weightedCenters z 20).2-(weightedAnchors z 1).2)-((weightedAnchors z 3).2-(weightedAnchors z 1).2)*((weightedCenters z 20).1-(weightedAnchors z 1).1) := by
  rw [← anchor1_binding z, ← anchor3_binding z, ← center20_binding z]
  simp only [u1752, u1751, u1750, u1749, u1748, u1747, u1254, u1253, u1155, u1151, sub_eq_add_neg, ]

theorem orientation_147_identity (z : Root.Vector) :
    u1758 z = ((weightedCenters z 26).1-(weightedAnchors z 3).1)*((weightedCenters z 20).2-(weightedAnchors z 3).2)-((weightedCenters z 26).2-(weightedAnchors z 3).2)*((weightedCenters z 20).1-(weightedAnchors z 3).1) := by
  rw [← anchor3_binding z, ← center26_binding z, ← center20_binding z]
  simp only [u1758, u1757, u1756, u1755, u1754, u1753, u1193, u1192, u1177, u1111, sub_eq_add_neg, ]

theorem orientation_148_identity (z : Root.Vector) :
    u1764 z = ((weightedAnchors z 2).1-(weightedAnchors z 1).1)*((weightedAnchors z 3).2-(weightedAnchors z 1).2)-((weightedAnchors z 2).2-(weightedAnchors z 1).2)*((weightedAnchors z 3).1-(weightedAnchors z 1).1) := by
  rw [← anchor1_binding z, ← anchor2_binding z, ← anchor3_binding z]
  simp only [u1764, u1763, u1762, u1761, u1760, u1759, u1254, u1253, u1155, u1151, sub_eq_add_neg, ]

theorem orientation_149_identity (z : Root.Vector) :
    u1768 z = ((weightedAnchors z 2).1-(weightedAnchors z 1).1)*((weightedCenters z 20).2-(weightedAnchors z 1).2)-((weightedAnchors z 2).2-(weightedAnchors z 1).2)*((weightedCenters z 20).1-(weightedAnchors z 1).1) := by
  rw [← anchor1_binding z, ← anchor2_binding z, ← center20_binding z]
  simp only [u1768, u1767, u1766, u1765, u1760, u1759, u1748, u1747, u1253, u1151, sub_eq_add_neg, ]

theorem orientation_150_identity (z : Root.Vector) :
    u1774 z = ((weightedAnchors z 3).1-(weightedAnchors z 2).1)*((weightedCenters z 20).2-(weightedAnchors z 2).2)-((weightedAnchors z 3).2-(weightedAnchors z 2).2)*((weightedCenters z 20).1-(weightedAnchors z 2).1) := by
  rw [← anchor2_binding z, ← anchor3_binding z, ← center20_binding z]
  simp only [u1774, u1773, u1772, u1771, u1770, u1769, u1162, u1161, u1135, u1131, sub_eq_add_neg, ]

theorem orientation_151_identity (z : Root.Vector) :
    u1778 z = ((weightedCenters z 21).1-(weightedAnchors z 3).1)*((weightedCenters z 26).2-(weightedAnchors z 3).2)-((weightedCenters z 21).2-(weightedAnchors z 3).2)*((weightedCenters z 26).1-(weightedAnchors z 3).1) := by
  rw [← anchor3_binding z, ← center21_binding z, ← center26_binding z]
  simp only [u1778, u1777, u1776, u1775, u1670, u1193, u1192, u1177, u1111, sub_eq_add_neg, ]

theorem orientation_152_identity (z : Root.Vector) :
    u1781 z = ((weightedCenters z 21).1-(weightedAnchors z 3).1)*((weightedCenters z 20).2-(weightedAnchors z 3).2)-((weightedCenters z 21).2-(weightedAnchors z 3).2)*((weightedCenters z 20).1-(weightedAnchors z 3).1) := by
  rw [← anchor3_binding z, ← center21_binding z, ← center20_binding z]
  simp only [u1781, u1780, u1779, u1755, u1754, u1753, u1670, u1192, u1177, u1111, sub_eq_add_neg, ]

theorem orientation_153_identity (z : Root.Vector) :
    u1788 z = ((weightedCenters z 26).1-(weightedCenters z 21).1)*((weightedCenters z 20).2-(weightedCenters z 21).2)-((weightedCenters z 26).2-(weightedCenters z 21).2)*((weightedCenters z 20).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← center26_binding z, ← center20_binding z]
  simp only [u1788, u1787, u1786, u1785, u1784, u1783, u1782, u1741, u1664, u1304, sub_eq_add_neg, ]

theorem orientation_154_identity (z : Root.Vector) :
    u1794 z = ((weightedAnchors z 0).1-(weightedCenters z 26).1)*((weightedAnchors z 1).2-(weightedCenters z 26).2)-((weightedAnchors z 0).2-(weightedCenters z 26).2)*((weightedAnchors z 1).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor0_binding z, ← anchor1_binding z]
  simp only [u1794, u1793, u1792, u1791, u1790, u1789, u1736, u1735, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_155_identity (z : Root.Vector) :
    u1798 z = ((weightedAnchors z 0).1-(weightedCenters z 26).1)*((weightedCenters z 20).2-(weightedCenters z 26).2)-((weightedAnchors z 0).2-(weightedCenters z 26).2)*((weightedCenters z 20).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor0_binding z, ← center20_binding z]
  simp only [u1798, u1797, u1796, u1795, u1790, u1789, u1742, u1741, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_156_identity (z : Root.Vector) :
    u1804 z = ((weightedAnchors z 1).1-(weightedAnchors z 0).1)*((weightedCenters z 20).2-(weightedAnchors z 0).2)-((weightedAnchors z 1).2-(weightedAnchors z 0).2)*((weightedCenters z 20).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor1_binding z, ← center20_binding z]
  simp only [u1804, u1803, u1802, u1801, u1800, u1799, u1244, u1243, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_157_identity (z : Root.Vector) :
    u1814 z = ((weightedCenters z 26).1-(weightedCenters z 20).1)*((weightedAnchors z 0).2-(weightedCenters z 20).2)-((weightedCenters z 26).2-(weightedCenters z 20).2)*((weightedAnchors z 0).1-(weightedCenters z 20).1) := by
  rw [← center20_binding z, ← center26_binding z, ← anchor0_binding z]
  simp only [u1814, u1813, u1812, u1811, u1810, u1809, u1808, u1807, u1806, u1805, sub_eq_add_neg, ]

theorem orientation_158_identity (z : Root.Vector) :
    u1820 z = ((weightedCenters z 26).1-(weightedCenters z 20).1)*((weightedCenters z 19).2-(weightedCenters z 20).2)-((weightedCenters z 26).2-(weightedCenters z 20).2)*((weightedCenters z 19).1-(weightedCenters z 20).1) := by
  rw [← center20_binding z, ← center26_binding z, ← center19_binding z]
  simp only [u1820, u1819, u1818, u1817, u1816, u1815, u1808, u1807, u1806, u1805, sub_eq_add_neg, ]

theorem orientation_159_identity (z : Root.Vector) :
    u1826 z = ((weightedAnchors z 0).1-(weightedCenters z 26).1)*((weightedCenters z 19).2-(weightedCenters z 26).2)-((weightedAnchors z 0).2-(weightedCenters z 26).2)*((weightedCenters z 19).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor0_binding z, ← center19_binding z]
  simp only [u1826, u1825, u1824, u1823, u1822, u1821, u1790, u1789, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_160_identity (z : Root.Vector) :
    u1832 z = ((weightedCenters z 20).1-(weightedAnchors z 0).1)*((weightedCenters z 19).2-(weightedAnchors z 0).2)-((weightedCenters z 20).2-(weightedAnchors z 0).2)*((weightedCenters z 19).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← center20_binding z, ← center19_binding z]
  simp only [u1832, u1831, u1830, u1829, u1828, u1827, u1800, u1799, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_161_identity (z : Root.Vector) :
    u1837 z = ((weightedCenters z 21).1-(weightedCenters z 20).1)*((weightedCenters z 26).2-(weightedCenters z 20).2)-((weightedCenters z 21).2-(weightedCenters z 20).2)*((weightedCenters z 26).1-(weightedCenters z 20).1) := by
  rw [← center20_binding z, ← center21_binding z, ← center26_binding z]
  simp only [u1837, u1836, u1835, u1834, u1833, u1808, u1807, u1806, u1805, sub_eq_add_neg, ]

theorem orientation_162_identity (z : Root.Vector) :
    u1840 z = ((weightedCenters z 21).1-(weightedCenters z 20).1)*((weightedCenters z 19).2-(weightedCenters z 20).2)-((weightedCenters z 21).2-(weightedCenters z 20).2)*((weightedCenters z 19).1-(weightedCenters z 20).1) := by
  rw [← center20_binding z, ← center21_binding z, ← center19_binding z]
  simp only [u1840, u1839, u1838, u1833, u1817, u1816, u1815, u1807, u1806, u1805, sub_eq_add_neg, ]

theorem orientation_163_identity (z : Root.Vector) :
    u1845 z = ((weightedCenters z 26).1-(weightedCenters z 21).1)*((weightedCenters z 19).2-(weightedCenters z 21).2)-((weightedCenters z 26).2-(weightedCenters z 21).2)*((weightedCenters z 19).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← center26_binding z, ← center19_binding z]
  simp only [u1845, u1844, u1843, u1842, u1841, u1821, u1783, u1782, u1664, u1304, sub_eq_add_neg, ]

theorem orientation_164_identity (z : Root.Vector) :
    u1849 z = ((weightedAnchors z 1).1-(weightedAnchors z 0).1)*((weightedCenters z 19).2-(weightedAnchors z 0).2)-((weightedAnchors z 1).2-(weightedAnchors z 0).2)*((weightedCenters z 19).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor1_binding z, ← center19_binding z]
  simp only [u1849, u1848, u1847, u1846, u1828, u1827, u1244, u1243, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_165_identity (z : Root.Vector) :
    u1855 z = ((weightedCenters z 20).1-(weightedAnchors z 1).1)*((weightedCenters z 19).2-(weightedAnchors z 1).2)-((weightedCenters z 20).2-(weightedAnchors z 1).2)*((weightedCenters z 19).1-(weightedAnchors z 1).1) := by
  rw [← anchor1_binding z, ← center20_binding z, ← center19_binding z]
  simp only [u1855, u1854, u1853, u1852, u1851, u1850, u1748, u1747, u1253, u1151, sub_eq_add_neg, ]

theorem orientation_166_identity (z : Root.Vector) :
    u1859 z = ((weightedAnchors z 2).1-(weightedAnchors z 1).1)*((weightedCenters z 19).2-(weightedAnchors z 1).2)-((weightedAnchors z 2).2-(weightedAnchors z 1).2)*((weightedCenters z 19).1-(weightedAnchors z 1).1) := by
  rw [← anchor1_binding z, ← anchor2_binding z, ← center19_binding z]
  simp only [u1859, u1858, u1857, u1856, u1851, u1850, u1760, u1759, u1253, u1151, sub_eq_add_neg, ]

theorem orientation_167_identity (z : Root.Vector) :
    u1865 z = ((weightedCenters z 20).1-(weightedAnchors z 2).1)*((weightedCenters z 19).2-(weightedAnchors z 2).2)-((weightedCenters z 20).2-(weightedAnchors z 2).2)*((weightedCenters z 19).1-(weightedAnchors z 2).1) := by
  rw [← anchor2_binding z, ← center20_binding z, ← center19_binding z]
  simp only [u1865, u1864, u1863, u1862, u1861, u1860, u1770, u1769, u1161, u1131, sub_eq_add_neg, ]

theorem orientation_168_identity (z : Root.Vector) :
    u1870 z = ((weightedAnchors z 14).1-(weightedCenters z 26).1)*((weightedAnchors z 0).2-(weightedCenters z 26).2)-((weightedAnchors z 14).2-(weightedCenters z 26).2)*((weightedAnchors z 0).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor14_binding z, ← anchor0_binding z]
  simp only [u1870, u1869, u1868, u1867, u1866, u1790, u1789, u1735, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_169_identity (z : Root.Vector) :
    u1874 z = ((weightedAnchors z 14).1-(weightedCenters z 26).1)*((weightedCenters z 19).2-(weightedCenters z 26).2)-((weightedAnchors z 14).2-(weightedCenters z 26).2)*((weightedCenters z 19).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor14_binding z, ← center19_binding z]
  simp only [u1874, u1873, u1872, u1871, u1866, u1822, u1821, u1735, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_170_identity (z : Root.Vector) :
    u1879 z = ((weightedAnchors z 0).1-(weightedAnchors z 14).1)*((weightedCenters z 19).2-(weightedAnchors z 14).2)-((weightedAnchors z 0).2-(weightedAnchors z 14).2)*((weightedCenters z 19).1-(weightedAnchors z 14).1) := by
  rw [← anchor14_binding z, ← anchor0_binding z, ← center19_binding z]
  simp only [u1879, u1878, u1877, u1876, u1875, u1850, u1154, u1153, u1152, u1151, sub_eq_add_neg, ]

theorem orientation_171_identity (z : Root.Vector) :
    u1889 z = ((weightedCenters z 26).1-(weightedCenters z 19).1)*((weightedAnchors z 14).2-(weightedCenters z 19).2)-((weightedCenters z 26).2-(weightedCenters z 19).2)*((weightedAnchors z 14).1-(weightedCenters z 19).1) := by
  rw [← center19_binding z, ← center26_binding z, ← anchor14_binding z]
  simp only [u1889, u1888, u1887, u1886, u1885, u1884, u1883, u1882, u1881, u1880, sub_eq_add_neg, ]

theorem orientation_172_identity (z : Root.Vector) :
    u1895 z = ((weightedCenters z 26).1-(weightedCenters z 19).1)*((weightedCenters z 18).2-(weightedCenters z 19).2)-((weightedCenters z 26).2-(weightedCenters z 19).2)*((weightedCenters z 18).1-(weightedCenters z 19).1) := by
  rw [← center19_binding z, ← center26_binding z, ← center18_binding z]
  simp only [u1895, u1894, u1893, u1892, u1891, u1890, u1883, u1882, u1881, u1880, sub_eq_add_neg, ]

theorem orientation_173_identity (z : Root.Vector) :
    u1900 z = ((weightedAnchors z 14).1-(weightedCenters z 26).1)*((weightedCenters z 18).2-(weightedCenters z 26).2)-((weightedAnchors z 14).2-(weightedCenters z 26).2)*((weightedCenters z 18).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor14_binding z, ← center18_binding z]
  simp only [u1900, u1899, u1898, u1897, u1896, u1866, u1741, u1735, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_174_identity (z : Root.Vector) :
    u1905 z = ((weightedCenters z 19).1-(weightedAnchors z 14).1)*((weightedCenters z 18).2-(weightedAnchors z 14).2)-((weightedCenters z 19).2-(weightedAnchors z 14).2)*((weightedCenters z 18).1-(weightedAnchors z 14).1) := by
  rw [← anchor14_binding z, ← center19_binding z, ← center18_binding z]
  simp only [u1905, u1904, u1903, u1902, u1901, u1875, u1850, u1747, u1153, u1151, sub_eq_add_neg, ]

theorem orientation_175_identity (z : Root.Vector) :
    u1909 z = ((weightedAnchors z 0).1-(weightedAnchors z 14).1)*((weightedCenters z 18).2-(weightedAnchors z 14).2)-((weightedAnchors z 0).2-(weightedAnchors z 14).2)*((weightedCenters z 18).1-(weightedAnchors z 14).1) := by
  rw [← anchor14_binding z, ← anchor0_binding z, ← center18_binding z]
  simp only [u1909, u1908, u1907, u1906, u1901, u1747, u1154, u1153, u1152, u1151, sub_eq_add_neg, ]

theorem orientation_176_identity (z : Root.Vector) :
    u1914 z = ((weightedCenters z 19).1-(weightedAnchors z 0).1)*((weightedCenters z 18).2-(weightedAnchors z 0).2)-((weightedCenters z 19).2-(weightedAnchors z 0).2)*((weightedCenters z 18).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← center19_binding z, ← center18_binding z]
  simp only [u1914, u1913, u1912, u1911, u1910, u1828, u1827, u1799, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_177_identity (z : Root.Vector) :
    u1916 z = ((weightedAnchors z 1).1-(weightedAnchors z 0).1)*((weightedCenters z 18).2-(weightedAnchors z 0).2)-((weightedAnchors z 1).2-(weightedAnchors z 0).2)*((weightedCenters z 18).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor1_binding z, ← center18_binding z]
  simp only [u1916, u1915, u1910, u1803, u1802, u1799, u1244, u1243, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_178_identity (z : Root.Vector) :
    u1921 z = ((weightedCenters z 19).1-(weightedAnchors z 1).1)*((weightedCenters z 18).2-(weightedAnchors z 1).2)-((weightedCenters z 19).2-(weightedAnchors z 1).2)*((weightedCenters z 18).1-(weightedAnchors z 1).1) := by
  rw [← anchor1_binding z, ← center19_binding z, ← center18_binding z]
  simp only [u1921, u1920, u1919, u1918, u1917, u1851, u1850, u1747, u1253, u1151, sub_eq_add_neg, ]

theorem orientation_179_identity (z : Root.Vector) :
    u1927 z = ((weightedCenters z 24).1-(weightedCenters z 21).1)*((weightedCenters z 25).2-(weightedCenters z 21).2)-((weightedCenters z 24).2-(weightedCenters z 21).2)*((weightedCenters z 25).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← center24_binding z, ← center25_binding z]
  simp only [u1927, u1926, u1925, u1924, u1923, u1922, u1782, u1566, u1314, u1304, sub_eq_add_neg, ]

theorem orientation_180_identity (z : Root.Vector) :
    u1933 z = ((weightedCenters z 24).1-(weightedCenters z 21).1)*((weightedCenters z 17).2-(weightedCenters z 21).2)-((weightedCenters z 24).2-(weightedCenters z 21).2)*((weightedCenters z 17).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← center24_binding z, ← center17_binding z]
  simp only [u1933, u1932, u1931, u1930, u1929, u1928, u1922, u1782, u1566, u1304, sub_eq_add_neg, ]

theorem orientation_181_identity (z : Root.Vector) :
    u1939 z = ((weightedCenters z 25).1-(weightedCenters z 24).1)*((weightedCenters z 17).2-(weightedCenters z 24).2)-((weightedCenters z 25).2-(weightedCenters z 24).2)*((weightedCenters z 17).1-(weightedCenters z 24).1) := by
  rw [← center24_binding z, ← center25_binding z, ← center17_binding z]
  simp only [u1939, u1938, u1937, u1936, u1935, u1934, u1520, u1519, u1518, u1517, sub_eq_add_neg, ]

theorem orientation_182_identity (z : Root.Vector) :
    u1945 z = ((weightedCenters z 21).1-(weightedCenters z 25).1)*((weightedCenters z 17).2-(weightedCenters z 25).2)-((weightedCenters z 21).2-(weightedCenters z 25).2)*((weightedCenters z 17).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← center21_binding z, ← center17_binding z]
  simp only [u1945, u1944, u1943, u1942, u1941, u1940, u1715, u1556, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_183_identity (z : Root.Vector) :
    u1948 z = ((weightedCenters z 26).1-(weightedCenters z 25).1)*((weightedCenters z 17).2-(weightedCenters z 25).2)-((weightedCenters z 26).2-(weightedCenters z 25).2)*((weightedCenters z 17).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← center26_binding z, ← center17_binding z]
  simp only [u1948, u1947, u1946, u1942, u1941, u1940, u1557, u1556, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_184_identity (z : Root.Vector) :
    u1953 z = ((weightedCenters z 21).1-(weightedCenters z 26).1)*((weightedCenters z 17).2-(weightedCenters z 26).2)-((weightedCenters z 21).2-(weightedCenters z 26).2)*((weightedCenters z 17).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← center21_binding z, ← center17_binding z]
  simp only [u1953, u1952, u1951, u1950, u1949, u1928, u1665, u1664, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_185_identity (z : Root.Vector) :
    u1958 z = ((weightedCenters z 22).1-(weightedCenters z 21).1)*((weightedCenters z 24).2-(weightedCenters z 21).2)-((weightedCenters z 22).2-(weightedCenters z 21).2)*((weightedCenters z 24).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← center22_binding z, ← center24_binding z]
  simp only [u1958, u1957, u1956, u1955, u1954, u1922, u1782, u1587, u1566, u1304, sub_eq_add_neg, ]

theorem orientation_186_identity (z : Root.Vector) :
    u1962 z = ((weightedCenters z 22).1-(weightedCenters z 21).1)*((weightedCenters z 17).2-(weightedCenters z 21).2)-((weightedCenters z 22).2-(weightedCenters z 21).2)*((weightedCenters z 17).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← center22_binding z, ← center17_binding z]
  simp only [u1962, u1961, u1960, u1959, u1954, u1929, u1928, u1782, u1587, u1304, sub_eq_add_neg, ]

theorem orientation_187_identity (z : Root.Vector) :
    u1968 z = ((weightedCenters z 24).1-(weightedCenters z 22).1)*((weightedCenters z 17).2-(weightedCenters z 22).2)-((weightedCenters z 24).2-(weightedCenters z 22).2)*((weightedCenters z 17).1-(weightedCenters z 22).1) := by
  rw [← center22_binding z, ← center24_binding z, ← center17_binding z]
  simp only [u1968, u1967, u1966, u1965, u1964, u1963, u1721, u1720, u1686, u1684, sub_eq_add_neg, ]

theorem orientation_188_identity (z : Root.Vector) :
    u1973 z = ((weightedCenters z 23).1-(weightedCenters z 22).1)*((weightedCenters z 24).2-(weightedCenters z 22).2)-((weightedCenters z 23).2-(weightedCenters z 22).2)*((weightedCenters z 24).1-(weightedCenters z 22).1) := by
  rw [← center22_binding z, ← center23_binding z, ← center24_binding z]
  simp only [u1973, u1972, u1971, u1970, u1969, u1721, u1720, u1686, u1684, sub_eq_add_neg, ]

theorem orientation_189_identity (z : Root.Vector) :
    u1976 z = ((weightedCenters z 23).1-(weightedCenters z 22).1)*((weightedCenters z 17).2-(weightedCenters z 22).2)-((weightedCenters z 23).2-(weightedCenters z 22).2)*((weightedCenters z 17).1-(weightedCenters z 22).1) := by
  rw [← center22_binding z, ← center23_binding z, ← center17_binding z]
  simp only [u1976, u1975, u1974, u1969, u1965, u1964, u1963, u1720, u1686, u1684, sub_eq_add_neg, ]

theorem orientation_190_identity (z : Root.Vector) :
    u1981 z = ((weightedCenters z 24).1-(weightedCenters z 23).1)*((weightedCenters z 17).2-(weightedCenters z 23).2)-((weightedCenters z 24).2-(weightedCenters z 23).2)*((weightedCenters z 17).1-(weightedCenters z 23).1) := by
  rw [← center23_binding z, ← center24_binding z, ← center17_binding z]
  simp only [u1981, u1980, u1979, u1978, u1977, u1934, u1614, u1573, u1521, u1517, sub_eq_add_neg, ]

theorem orientation_191_identity (z : Root.Vector) :
    u1985 z = ((weightedCenters z 19).1-(weightedCenters z 26).1)*((weightedCenters z 21).2-(weightedCenters z 26).2)-((weightedCenters z 19).2-(weightedCenters z 26).2)*((weightedCenters z 21).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← center19_binding z, ← center21_binding z]
  simp only [u1985, u1984, u1983, u1982, u1822, u1821, u1665, u1664, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_192_identity (z : Root.Vector) :
    u1989 z = ((weightedCenters z 19).1-(weightedCenters z 26).1)*((weightedCenters z 17).2-(weightedCenters z 26).2)-((weightedCenters z 19).2-(weightedCenters z 26).2)*((weightedCenters z 17).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← center19_binding z, ← center17_binding z]
  simp only [u1989, u1988, u1987, u1986, u1949, u1928, u1822, u1821, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_193_identity (z : Root.Vector) :
    u1996 z = ((weightedCenters z 21).1-(weightedCenters z 19).1)*((weightedCenters z 17).2-(weightedCenters z 19).2)-((weightedCenters z 21).2-(weightedCenters z 19).2)*((weightedCenters z 17).1-(weightedCenters z 19).1) := by
  rw [← center19_binding z, ← center21_binding z, ← center17_binding z]
  simp only [u1996, u1995, u1994, u1993, u1992, u1991, u1990, u1882, u1881, u1880, sub_eq_add_neg, ]

theorem orientation_194_identity (z : Root.Vector) :
    u2004 z = ((weightedCenters z 19).1-(weightedCenters z 17).1)*((weightedCenters z 21).2-(weightedCenters z 17).2)-((weightedCenters z 19).2-(weightedCenters z 17).2)*((weightedCenters z 21).1-(weightedCenters z 17).1) := by
  rw [← center17_binding z, ← center19_binding z, ← center21_binding z]
  simp only [u2004, u2003, u2002, u2001, u2000, u1999, u1998, u1997, u880, u878, sub_eq_add_neg, ]

theorem orientation_195_identity (z : Root.Vector) :
    u2010 z = ((weightedCenters z 19).1-(weightedCenters z 17).1)*((weightedCenters z 16).2-(weightedCenters z 17).2)-((weightedCenters z 19).2-(weightedCenters z 17).2)*((weightedCenters z 16).1-(weightedCenters z 17).1) := by
  rw [← center17_binding z, ← center19_binding z, ← center16_binding z]
  simp only [u2010, u2009, u2008, u2007, u2006, u2005, u1998, u1997, u880, u878, sub_eq_add_neg, ]

theorem orientation_196_identity (z : Root.Vector) :
    u2016 z = ((weightedCenters z 21).1-(weightedCenters z 19).1)*((weightedCenters z 16).2-(weightedCenters z 19).2)-((weightedCenters z 21).2-(weightedCenters z 19).2)*((weightedCenters z 16).1-(weightedCenters z 19).1) := by
  rw [← center19_binding z, ← center21_binding z, ← center16_binding z]
  simp only [u2016, u2015, u2014, u2013, u2012, u2011, u1990, u1882, u1881, u1880, sub_eq_add_neg, ]

theorem orientation_197_identity (z : Root.Vector) :
    u2022 z = ((weightedCenters z 17).1-(weightedCenters z 21).1)*((weightedCenters z 16).2-(weightedCenters z 21).2)-((weightedCenters z 17).2-(weightedCenters z 21).2)*((weightedCenters z 16).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← center17_binding z, ← center16_binding z]
  simp only [u2022, u2021, u2020, u2019, u2018, u2017, u1929, u1928, u1782, u1304, sub_eq_add_neg, ]

theorem orientation_198_identity (z : Root.Vector) :
    u2026 z = ((weightedCenters z 22).1-(weightedCenters z 21).1)*((weightedCenters z 16).2-(weightedCenters z 21).2)-((weightedCenters z 22).2-(weightedCenters z 21).2)*((weightedCenters z 16).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← center22_binding z, ← center16_binding z]
  simp only [u2026, u2025, u2024, u2023, u2018, u2017, u1954, u1782, u1587, u1304, sub_eq_add_neg, ]

theorem orientation_199_identity (z : Root.Vector) :
    u2032 z = ((weightedCenters z 17).1-(weightedCenters z 22).1)*((weightedCenters z 16).2-(weightedCenters z 22).2)-((weightedCenters z 17).2-(weightedCenters z 22).2)*((weightedCenters z 16).1-(weightedCenters z 22).1) := by
  rw [← center22_binding z, ← center17_binding z, ← center16_binding z]
  simp only [u2032, u2031, u2030, u2029, u2028, u2027, u1964, u1963, u1686, u1684, sub_eq_add_neg, ]

theorem orientation_200_identity (z : Root.Vector) :
    u2037 z = ((weightedCenters z 20).1-(weightedCenters z 19).1)*((weightedCenters z 21).2-(weightedCenters z 19).2)-((weightedCenters z 20).2-(weightedCenters z 19).2)*((weightedCenters z 21).1-(weightedCenters z 19).1) := by
  rw [← center19_binding z, ← center20_binding z, ← center21_binding z]
  simp only [u2037, u2036, u2035, u2034, u2033, u1990, u1890, u1882, u1881, u1880, sub_eq_add_neg, ]

theorem orientation_201_identity (z : Root.Vector) :
    u2041 z = ((weightedCenters z 20).1-(weightedCenters z 19).1)*((weightedCenters z 16).2-(weightedCenters z 19).2)-((weightedCenters z 20).2-(weightedCenters z 19).2)*((weightedCenters z 16).1-(weightedCenters z 19).1) := by
  rw [← center19_binding z, ← center20_binding z, ← center16_binding z]
  simp only [u2041, u2040, u2039, u2038, u2033, u2012, u2011, u1890, u1882, u1880, sub_eq_add_neg, ]

theorem orientation_202_identity (z : Root.Vector) :
    u2047 z = ((weightedCenters z 21).1-(weightedCenters z 20).1)*((weightedCenters z 16).2-(weightedCenters z 20).2)-((weightedCenters z 21).2-(weightedCenters z 20).2)*((weightedCenters z 16).1-(weightedCenters z 20).1) := by
  rw [← center20_binding z, ← center21_binding z, ← center16_binding z]
  simp only [u2047, u2046, u2045, u2044, u2043, u2042, u1833, u1807, u1806, u1805, sub_eq_add_neg, ]

theorem orientation_203_identity (z : Root.Vector) :
    u2052 z = ((weightedCenters z 26).1-(weightedCenters z 17).1)*((weightedCenters z 19).2-(weightedCenters z 17).2)-((weightedCenters z 26).2-(weightedCenters z 17).2)*((weightedCenters z 19).1-(weightedCenters z 17).1) := by
  rw [← center17_binding z, ← center26_binding z, ← center19_binding z]
  simp only [u2052, u2051, u2050, u2049, u2048, u1999, u1998, u1997, u880, u878, sub_eq_add_neg, ]

theorem orientation_204_identity (z : Root.Vector) :
    u2058 z = ((weightedCenters z 26).1-(weightedCenters z 17).1)*((weightedCenters z 15).2-(weightedCenters z 17).2)-((weightedCenters z 26).2-(weightedCenters z 17).2)*((weightedCenters z 15).1-(weightedCenters z 17).1) := by
  rw [← center17_binding z, ← center26_binding z, ← center15_binding z]
  simp only [u2058, u2057, u2056, u2055, u2054, u2053, u2048, u1999, u880, u878, sub_eq_add_neg, ]

theorem orientation_205_identity (z : Root.Vector) :
    u2064 z = ((weightedCenters z 19).1-(weightedCenters z 26).1)*((weightedCenters z 15).2-(weightedCenters z 26).2)-((weightedCenters z 19).2-(weightedCenters z 26).2)*((weightedCenters z 15).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← center19_binding z, ← center15_binding z]
  simp only [u2064, u2063, u2062, u2061, u2060, u2059, u1822, u1821, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_206_identity (z : Root.Vector) :
    u2070 z = ((weightedCenters z 17).1-(weightedCenters z 19).1)*((weightedCenters z 15).2-(weightedCenters z 19).2)-((weightedCenters z 17).2-(weightedCenters z 19).2)*((weightedCenters z 15).1-(weightedCenters z 19).1) := by
  rw [← center19_binding z, ← center17_binding z, ← center15_binding z]
  simp only [u2070, u2069, u2068, u2067, u2066, u2065, u1992, u1991, u1882, u1880, sub_eq_add_neg, ]

theorem orientation_207_identity (z : Root.Vector) :
    u2074 z = ((weightedCenters z 16).1-(weightedCenters z 19).1)*((weightedCenters z 17).2-(weightedCenters z 19).2)-((weightedCenters z 16).2-(weightedCenters z 19).2)*((weightedCenters z 17).1-(weightedCenters z 19).1) := by
  rw [← center19_binding z, ← center16_binding z, ← center17_binding z]
  simp only [u2074, u2073, u2072, u2071, u2012, u2011, u1992, u1991, u1882, u1880, sub_eq_add_neg, ]

theorem orientation_208_identity (z : Root.Vector) :
    u2078 z = ((weightedCenters z 16).1-(weightedCenters z 19).1)*((weightedCenters z 15).2-(weightedCenters z 19).2)-((weightedCenters z 16).2-(weightedCenters z 19).2)*((weightedCenters z 15).1-(weightedCenters z 19).1) := by
  rw [← center19_binding z, ← center16_binding z, ← center15_binding z]
  simp only [u2078, u2077, u2076, u2075, u2066, u2065, u2012, u2011, u1882, u1880, sub_eq_add_neg, ]

theorem orientation_209_identity (z : Root.Vector) :
    u2086 z = ((weightedCenters z 17).1-(weightedCenters z 16).1)*((weightedCenters z 15).2-(weightedCenters z 16).2)-((weightedCenters z 17).2-(weightedCenters z 16).2)*((weightedCenters z 15).1-(weightedCenters z 16).1) := by
  rw [← center16_binding z, ← center17_binding z, ← center15_binding z]
  simp only [u2086, u2085, u2084, u2083, u2082, u2081, u2080, u2079, u806, u804, sub_eq_add_neg, ]

theorem orientation_210_identity (z : Root.Vector) :
    u2090 z = ((weightedCenters z 25).1-(weightedCenters z 17).1)*((weightedCenters z 26).2-(weightedCenters z 17).2)-((weightedCenters z 25).2-(weightedCenters z 17).2)*((weightedCenters z 26).1-(weightedCenters z 17).1) := by
  rw [← center17_binding z, ← center25_binding z, ← center26_binding z]
  simp only [u2090, u2089, u2088, u2087, u2048, u1999, u917, u916, u880, u878, sub_eq_add_neg, ]

theorem orientation_211_identity (z : Root.Vector) :
    u2094 z = ((weightedCenters z 25).1-(weightedCenters z 17).1)*((weightedCenters z 15).2-(weightedCenters z 17).2)-((weightedCenters z 25).2-(weightedCenters z 17).2)*((weightedCenters z 15).1-(weightedCenters z 17).1) := by
  rw [← center17_binding z, ← center25_binding z, ← center15_binding z]
  simp only [u2094, u2093, u2092, u2091, u2054, u2053, u917, u916, u880, u878, sub_eq_add_neg, ]

theorem orientation_212_identity (z : Root.Vector) :
    u2100 z = ((weightedCenters z 26).1-(weightedCenters z 25).1)*((weightedCenters z 15).2-(weightedCenters z 25).2)-((weightedCenters z 26).2-(weightedCenters z 25).2)*((weightedCenters z 15).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← center26_binding z, ← center15_binding z]
  simp only [u2100, u2099, u2098, u2097, u2096, u2095, u1557, u1556, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_213_identity (z : Root.Vector) :
    u2104 z = ((weightedCenters z 18).1-(weightedCenters z 26).1)*((weightedCenters z 19).2-(weightedCenters z 26).2)-((weightedCenters z 18).2-(weightedCenters z 26).2)*((weightedCenters z 19).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← center18_binding z, ← center19_binding z]
  simp only [u2104, u2103, u2102, u2101, u1896, u1822, u1821, u1741, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_214_identity (z : Root.Vector) :
    u2108 z = ((weightedCenters z 18).1-(weightedCenters z 26).1)*((weightedCenters z 15).2-(weightedCenters z 26).2)-((weightedCenters z 18).2-(weightedCenters z 26).2)*((weightedCenters z 15).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← center18_binding z, ← center15_binding z]
  simp only [u2108, u2107, u2106, u2105, u2060, u2059, u1896, u1741, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_215_identity (z : Root.Vector) :
    u2116 z = ((weightedCenters z 19).1-(weightedCenters z 18).1)*((weightedCenters z 15).2-(weightedCenters z 18).2)-((weightedCenters z 19).2-(weightedCenters z 18).2)*((weightedCenters z 15).1-(weightedCenters z 18).1) := by
  rw [← center18_binding z, ← center19_binding z, ← center15_binding z]
  simp only [u2116, u2115, u2114, u2113, u2112, u2111, u2110, u2109, u1815, u1805, sub_eq_add_neg, ]

theorem orientation_216_identity (z : Root.Vector) :
    u2122 z = ((weightedAnchors z 13).1-(weightedCenters z 26).1)*((weightedAnchors z 14).2-(weightedCenters z 26).2)-((weightedAnchors z 13).2-(weightedCenters z 26).2)*((weightedAnchors z 14).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor13_binding z, ← anchor14_binding z]
  simp only [u2122, u2121, u2120, u2119, u2118, u2117, u1866, u1735, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_217_identity (z : Root.Vector) :
    u2128 z = ((weightedAnchors z 13).1-(weightedCenters z 26).1)*((weightedCenters z 14).2-(weightedCenters z 26).2)-((weightedAnchors z 13).2-(weightedCenters z 26).2)*((weightedCenters z 14).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor13_binding z, ← center14_binding z]
  simp only [u2128, u2127, u2126, u2125, u2124, u2123, u2118, u2117, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_218_identity (z : Root.Vector) :
    u2134 z = ((weightedAnchors z 14).1-(weightedAnchors z 13).1)*((weightedCenters z 14).2-(weightedAnchors z 13).2)-((weightedAnchors z 14).2-(weightedAnchors z 13).2)*((weightedCenters z 14).1-(weightedAnchors z 13).1) := by
  rw [← anchor13_binding z, ← anchor14_binding z, ← center14_binding z]
  simp only [u2134, u2133, u2132, u2131, u2130, u2129, u1142, u1141, u1133, u1131, sub_eq_add_neg, ]

theorem orientation_219_identity (z : Root.Vector) :
    u2140 z = ((weightedCenters z 26).1-(weightedAnchors z 14).1)*((weightedCenters z 14).2-(weightedAnchors z 14).2)-((weightedCenters z 26).2-(weightedAnchors z 14).2)*((weightedCenters z 14).1-(weightedAnchors z 14).1) := by
  rw [← anchor14_binding z, ← center26_binding z, ← center14_binding z]
  simp only [u2140, u2139, u2138, u2137, u2136, u2135, u1224, u1223, u1153, u1151, sub_eq_add_neg, ]

theorem orientation_220_identity (z : Root.Vector) :
    u2144 z = ((weightedCenters z 18).1-(weightedAnchors z 14).1)*((weightedCenters z 26).2-(weightedAnchors z 14).2)-((weightedCenters z 18).2-(weightedAnchors z 14).2)*((weightedCenters z 26).1-(weightedAnchors z 14).1) := by
  rw [← anchor14_binding z, ← center18_binding z, ← center26_binding z]
  simp only [u2144, u2143, u2142, u2141, u1901, u1747, u1224, u1223, u1153, u1151, sub_eq_add_neg, ]

theorem orientation_221_identity (z : Root.Vector) :
    u2148 z = ((weightedCenters z 18).1-(weightedAnchors z 14).1)*((weightedCenters z 14).2-(weightedAnchors z 14).2)-((weightedCenters z 18).2-(weightedAnchors z 14).2)*((weightedCenters z 14).1-(weightedAnchors z 14).1) := by
  rw [← anchor14_binding z, ← center18_binding z, ← center14_binding z]
  simp only [u2148, u2147, u2146, u2145, u2136, u2135, u1901, u1747, u1153, u1151, sub_eq_add_neg, ]

theorem orientation_222_identity (z : Root.Vector) :
    u2155 z = ((weightedCenters z 26).1-(weightedCenters z 18).1)*((weightedCenters z 14).2-(weightedCenters z 18).2)-((weightedCenters z 26).2-(weightedCenters z 18).2)*((weightedCenters z 14).1-(weightedCenters z 18).1) := by
  rw [← center18_binding z, ← center26_binding z, ← center14_binding z]
  simp only [u2155, u2154, u2153, u2152, u2151, u2150, u2149, u2109, u1806, u1805, sub_eq_add_neg, ]

theorem orientation_223_identity (z : Root.Vector) :
    u2160 z = ((weightedAnchors z 12).1-(weightedCenters z 26).1)*((weightedAnchors z 13).2-(weightedCenters z 26).2)-((weightedAnchors z 12).2-(weightedCenters z 26).2)*((weightedAnchors z 13).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor12_binding z, ← anchor13_binding z]
  simp only [u2160, u2159, u2158, u2157, u2156, u2118, u2117, u1658, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_224_identity (z : Root.Vector) :
    u2166 z = ((weightedAnchors z 12).1-(weightedCenters z 26).1)*((weightedCenters z 13).2-(weightedCenters z 26).2)-((weightedAnchors z 12).2-(weightedCenters z 26).2)*((weightedCenters z 13).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← anchor12_binding z, ← center13_binding z]
  simp only [u2166, u2165, u2164, u2163, u2162, u2161, u2156, u1658, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_225_identity (z : Root.Vector) :
    u2172 z = ((weightedAnchors z 13).1-(weightedAnchors z 12).1)*((weightedCenters z 13).2-(weightedAnchors z 12).2)-((weightedAnchors z 13).2-(weightedAnchors z 12).2)*((weightedCenters z 13).1-(weightedAnchors z 12).1) := by
  rw [← anchor12_binding z, ← anchor13_binding z, ← center13_binding z]
  simp only [u2172, u2171, u2170, u2169, u2168, u2167, u1122, u1121, u1113, u1111, sub_eq_add_neg, ]

theorem orientation_226_identity (z : Root.Vector) :
    u2178 z = ((weightedCenters z 26).1-(weightedAnchors z 13).1)*((weightedCenters z 13).2-(weightedAnchors z 13).2)-((weightedCenters z 26).2-(weightedAnchors z 13).2)*((weightedCenters z 13).1-(weightedAnchors z 13).1) := by
  rw [← anchor13_binding z, ← center26_binding z, ← center13_binding z]
  simp only [u2178, u2177, u2176, u2175, u2174, u2173, u1214, u1213, u1133, u1131, sub_eq_add_neg, ]

theorem orientation_227_identity (z : Root.Vector) :
    u2182 z = ((weightedCenters z 14).1-(weightedAnchors z 13).1)*((weightedCenters z 26).2-(weightedAnchors z 13).2)-((weightedCenters z 14).2-(weightedAnchors z 13).2)*((weightedCenters z 26).1-(weightedAnchors z 13).1) := by
  rw [← anchor13_binding z, ← center14_binding z, ← center26_binding z]
  simp only [u2182, u2181, u2180, u2179, u2130, u2129, u1214, u1213, u1133, u1131, sub_eq_add_neg, ]

theorem orientation_228_identity (z : Root.Vector) :
    u2186 z = ((weightedCenters z 14).1-(weightedAnchors z 13).1)*((weightedCenters z 13).2-(weightedAnchors z 13).2)-((weightedCenters z 14).2-(weightedAnchors z 13).2)*((weightedCenters z 13).1-(weightedAnchors z 13).1) := by
  rw [← anchor13_binding z, ← center14_binding z, ← center13_binding z]
  simp only [u2186, u2185, u2184, u2183, u2174, u2173, u2130, u2129, u1133, u1131, sub_eq_add_neg, ]

theorem orientation_229_identity (z : Root.Vector) :
    u2195 z = ((weightedCenters z 26).1-(weightedCenters z 14).1)*((weightedCenters z 13).2-(weightedCenters z 14).2)-((weightedCenters z 26).2-(weightedCenters z 14).2)*((weightedCenters z 13).1-(weightedCenters z 14).1) := by
  rw [← center14_binding z, ← center26_binding z, ← center13_binding z]
  simp only [u2195, u2194, u2193, u2192, u2191, u2190, u2189, u2188, u2187, u368, sub_eq_add_neg, ]

theorem orientation_230_identity (z : Root.Vector) :
    u2200 z = ((weightedCenters z 18).1-(weightedCenters z 14).1)*((weightedCenters z 26).2-(weightedCenters z 14).2)-((weightedCenters z 18).2-(weightedCenters z 14).2)*((weightedCenters z 26).1-(weightedCenters z 14).1) := by
  rw [← center14_binding z, ← center18_binding z, ← center26_binding z]
  simp only [u2200, u2199, u2198, u2197, u2196, u2189, u2188, u2187, u372, u368, sub_eq_add_neg, ]

theorem orientation_231_identity (z : Root.Vector) :
    u2204 z = ((weightedCenters z 18).1-(weightedCenters z 14).1)*((weightedCenters z 13).2-(weightedCenters z 14).2)-((weightedCenters z 18).2-(weightedCenters z 14).2)*((weightedCenters z 13).1-(weightedCenters z 14).1) := by
  rw [← center14_binding z, ← center18_binding z, ← center13_binding z]
  simp only [u2204, u2203, u2202, u2201, u2196, u2191, u2190, u2188, u372, u368, sub_eq_add_neg, ]

theorem orientation_232_identity (z : Root.Vector) :
    u2210 z = ((weightedCenters z 26).1-(weightedCenters z 18).1)*((weightedCenters z 13).2-(weightedCenters z 18).2)-((weightedCenters z 26).2-(weightedCenters z 18).2)*((weightedCenters z 13).1-(weightedCenters z 18).1) := by
  rw [← center18_binding z, ← center26_binding z, ← center13_binding z]
  simp only [u2210, u2209, u2208, u2207, u2206, u2205, u2149, u2109, u1806, u1805, sub_eq_add_neg, ]

theorem orientation_233_identity (z : Root.Vector) :
    u2217 z = ((weightedAnchors z 11).1-(weightedCenters z 25).1)*((weightedAnchors z 12).2-(weightedCenters z 25).2)-((weightedAnchors z 11).2-(weightedCenters z 25).2)*((weightedAnchors z 12).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← anchor11_binding z, ← anchor12_binding z]
  simp only [u2217, u2216, u2215, u2214, u2213, u2212, u2211, u1541, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_234_identity (z : Root.Vector) :
    u2223 z = ((weightedAnchors z 11).1-(weightedCenters z 25).1)*((weightedCenters z 12).2-(weightedCenters z 25).2)-((weightedAnchors z 11).2-(weightedCenters z 25).2)*((weightedCenters z 12).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← anchor11_binding z, ← center12_binding z]
  simp only [u2223, u2222, u2221, u2220, u2219, u2218, u2211, u1541, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_235_identity (z : Root.Vector) :
    u2229 z = ((weightedAnchors z 12).1-(weightedAnchors z 11).1)*((weightedCenters z 12).2-(weightedAnchors z 11).2)-((weightedAnchors z 12).2-(weightedAnchors z 11).2)*((weightedCenters z 12).1-(weightedAnchors z 11).1) := by
  rw [← anchor11_binding z, ← anchor12_binding z, ← center12_binding z]
  simp only [u2229, u2228, u2227, u2226, u2225, u2224, u1102, u1087, u1023, u1021, sub_eq_add_neg, ]

theorem orientation_236_identity (z : Root.Vector) :
    u2235 z = ((weightedCenters z 25).1-(weightedAnchors z 12).1)*((weightedCenters z 12).2-(weightedAnchors z 12).2)-((weightedCenters z 25).2-(weightedAnchors z 12).2)*((weightedCenters z 12).1-(weightedAnchors z 12).1) := by
  rw [← anchor12_binding z, ← center25_binding z, ← center12_binding z]
  simp only [u2235, u2234, u2233, u2232, u2231, u2230, u1337, u1336, u1113, u1111, sub_eq_add_neg, ]

theorem orientation_237_identity (z : Root.Vector) :
    u2239 z = ((weightedCenters z 26).1-(weightedAnchors z 12).1)*((weightedCenters z 12).2-(weightedAnchors z 12).2)-((weightedCenters z 26).2-(weightedAnchors z 12).2)*((weightedCenters z 12).1-(weightedAnchors z 12).1) := by
  rw [← anchor12_binding z, ← center26_binding z, ← center12_binding z]
  simp only [u2239, u2238, u2237, u2236, u2231, u2230, u1204, u1192, u1113, u1111, sub_eq_add_neg, ]

theorem orientation_238_identity (z : Root.Vector) :
    u2245 z = ((weightedCenters z 25).1-(weightedCenters z 26).1)*((weightedCenters z 12).2-(weightedCenters z 26).2)-((weightedCenters z 25).2-(weightedCenters z 26).2)*((weightedCenters z 12).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← center25_binding z, ← center12_binding z]
  simp only [u2245, u2244, u2243, u2242, u2241, u2240, u1315, u1314, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_239_identity (z : Root.Vector) :
    u2249 z = ((weightedCenters z 13).1-(weightedAnchors z 12).1)*((weightedCenters z 26).2-(weightedAnchors z 12).2)-((weightedCenters z 13).2-(weightedAnchors z 12).2)*((weightedCenters z 26).1-(weightedAnchors z 12).1) := by
  rw [← anchor12_binding z, ← center13_binding z, ← center26_binding z]
  simp only [u2249, u2248, u2247, u2246, u2168, u2167, u1204, u1192, u1113, u1111, sub_eq_add_neg, ]

theorem orientation_240_identity (z : Root.Vector) :
    u2253 z = ((weightedCenters z 13).1-(weightedAnchors z 12).1)*((weightedCenters z 12).2-(weightedAnchors z 12).2)-((weightedCenters z 13).2-(weightedAnchors z 12).2)*((weightedCenters z 12).1-(weightedAnchors z 12).1) := by
  rw [← anchor12_binding z, ← center13_binding z, ← center12_binding z]
  simp only [u2253, u2252, u2251, u2250, u2231, u2230, u2168, u2167, u1113, u1111, sub_eq_add_neg, ]

theorem orientation_241_identity (z : Root.Vector) :
    u2261 z = ((weightedCenters z 26).1-(weightedCenters z 13).1)*((weightedCenters z 12).2-(weightedCenters z 13).2)-((weightedCenters z 26).2-(weightedCenters z 13).2)*((weightedCenters z 12).1-(weightedCenters z 13).1) := by
  rw [← center13_binding z, ← center26_binding z, ← center12_binding z]
  simp only [u2261, u2260, u2259, u2258, u2257, u2256, u2255, u2254, u649, u647, sub_eq_add_neg, ]

theorem orientation_242_identity (z : Root.Vector) :
    u2265 z = ((weightedCenters z 24).1-(weightedCenters z 25).1)*((weightedAnchors z 11).2-(weightedCenters z 25).2)-((weightedCenters z 24).2-(weightedCenters z 25).2)*((weightedAnchors z 11).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← center24_binding z, ← anchor11_binding z]
  simp only [u2265, u2264, u2263, u2262, u2211, u1541, u1428, u1427, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_243_identity (z : Root.Vector) :
    u2269 z = ((weightedCenters z 24).1-(weightedCenters z 25).1)*((weightedCenters z 12).2-(weightedCenters z 25).2)-((weightedCenters z 24).2-(weightedCenters z 25).2)*((weightedCenters z 12).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← center24_binding z, ← center12_binding z]
  simp only [u2269, u2268, u2267, u2266, u2219, u2218, u1428, u1427, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_244_identity (z : Root.Vector) :
    u2276 z = ((weightedAnchors z 11).1-(weightedCenters z 24).1)*((weightedCenters z 12).2-(weightedCenters z 24).2)-((weightedAnchors z 11).2-(weightedCenters z 24).2)*((weightedCenters z 12).1-(weightedCenters z 24).1) := by
  rw [← center24_binding z, ← anchor11_binding z, ← center12_binding z]
  simp only [u2276, u2275, u2274, u2273, u2272, u2271, u2270, u1575, u1519, u1517, sub_eq_add_neg, ]

theorem orientation_245_identity (z : Root.Vector) :
    u2282 z = ((weightedAnchors z 10).1-(weightedCenters z 24).1)*((weightedAnchors z 11).2-(weightedCenters z 24).2)-((weightedAnchors z 10).2-(weightedCenters z 24).2)*((weightedAnchors z 11).1-(weightedCenters z 24).1) := by
  rw [← center24_binding z, ← anchor10_binding z, ← anchor11_binding z]
  simp only [u2282, u2281, u2280, u2279, u2278, u2277, u2270, u1575, u1519, u1517, sub_eq_add_neg, ]

theorem orientation_246_identity (z : Root.Vector) :
    u2286 z = ((weightedAnchors z 10).1-(weightedCenters z 24).1)*((weightedCenters z 12).2-(weightedCenters z 24).2)-((weightedAnchors z 10).2-(weightedCenters z 24).2)*((weightedCenters z 12).1-(weightedCenters z 24).1) := by
  rw [← center24_binding z, ← anchor10_binding z, ← center12_binding z]
  simp only [u2286, u2285, u2284, u2283, u2278, u2277, u2272, u2271, u1519, u1517, sub_eq_add_neg, ]

theorem orientation_247_identity (z : Root.Vector) :
    u2292 z = ((weightedAnchors z 11).1-(weightedAnchors z 10).1)*((weightedCenters z 12).2-(weightedAnchors z 10).2)-((weightedAnchors z 11).2-(weightedAnchors z 10).2)*((weightedCenters z 12).1-(weightedAnchors z 10).1) := by
  rw [← anchor10_binding z, ← anchor11_binding z, ← center12_binding z]
  simp only [u2292, u2291, u2290, u2289, u2288, u2287, u1012, u1011, u1003, u1001, sub_eq_add_neg, ]

theorem orientation_248_identity (z : Root.Vector) :
    u2300 z = ((weightedCenters z 24).1-(weightedCenters z 12).1)*((weightedAnchors z 10).2-(weightedCenters z 12).2)-((weightedCenters z 24).2-(weightedCenters z 12).2)*((weightedAnchors z 10).1-(weightedCenters z 12).1) := by
  rw [← center12_binding z, ← center24_binding z, ← anchor10_binding z]
  simp only [u2300, u2299, u2298, u2297, u2296, u2295, u2294, u2293, u615, u613, sub_eq_add_neg, ]

theorem orientation_249_identity (z : Root.Vector) :
    u2306 z = ((weightedCenters z 24).1-(weightedCenters z 12).1)*((weightedCenters z 11).2-(weightedCenters z 12).2)-((weightedCenters z 24).2-(weightedCenters z 12).2)*((weightedCenters z 11).1-(weightedCenters z 12).1) := by
  rw [← center12_binding z, ← center24_binding z, ← center11_binding z]
  simp only [u2306, u2305, u2304, u2303, u2302, u2301, u2294, u2293, u615, u613, sub_eq_add_neg, ]

theorem orientation_250_identity (z : Root.Vector) :
    u2312 z = ((weightedAnchors z 10).1-(weightedCenters z 24).1)*((weightedCenters z 11).2-(weightedCenters z 24).2)-((weightedAnchors z 10).2-(weightedCenters z 24).2)*((weightedCenters z 11).1-(weightedCenters z 24).1) := by
  rw [← center24_binding z, ← anchor10_binding z, ← center11_binding z]
  simp only [u2312, u2311, u2310, u2309, u2308, u2307, u2278, u2277, u1519, u1517, sub_eq_add_neg, ]

theorem orientation_251_identity (z : Root.Vector) :
    u2318 z = ((weightedCenters z 12).1-(weightedAnchors z 10).1)*((weightedCenters z 11).2-(weightedAnchors z 10).2)-((weightedCenters z 12).2-(weightedAnchors z 10).2)*((weightedCenters z 11).1-(weightedAnchors z 10).1) := by
  rw [← anchor10_binding z, ← center12_binding z, ← center11_binding z]
  simp only [u2318, u2317, u2316, u2315, u2314, u2313, u2288, u2287, u1003, u1001, sub_eq_add_neg, ]

theorem orientation_252_identity (z : Root.Vector) :
    u2322 z = ((weightedAnchors z 11).1-(weightedAnchors z 10).1)*((weightedCenters z 11).2-(weightedAnchors z 10).2)-((weightedAnchors z 11).2-(weightedAnchors z 10).2)*((weightedCenters z 11).1-(weightedAnchors z 10).1) := by
  rw [← anchor10_binding z, ← anchor11_binding z, ← center11_binding z]
  simp only [u2322, u2321, u2320, u2319, u2314, u2313, u1012, u1011, u1003, u1001, sub_eq_add_neg, ]

theorem orientation_253_identity (z : Root.Vector) :
    u2328 z = ((weightedCenters z 12).1-(weightedAnchors z 11).1)*((weightedCenters z 11).2-(weightedAnchors z 11).2)-((weightedCenters z 12).2-(weightedAnchors z 11).2)*((weightedCenters z 11).1-(weightedAnchors z 11).1) := by
  rw [← anchor11_binding z, ← center12_binding z, ← center11_binding z]
  simp only [u2328, u2327, u2326, u2325, u2324, u2323, u2225, u2224, u1023, u1021, sub_eq_add_neg, ]

theorem orientation_254_identity (z : Root.Vector) :
    u2334 z = ((weightedCenters z 25).1-(weightedCenters z 12).1)*((weightedCenters z 24).2-(weightedCenters z 12).2)-((weightedCenters z 25).2-(weightedCenters z 12).2)*((weightedCenters z 24).1-(weightedCenters z 12).1) := by
  rw [← center12_binding z, ← center25_binding z, ← center24_binding z]
  simp only [u2334, u2333, u2332, u2331, u2330, u2329, u2294, u2293, u615, u613, sub_eq_add_neg, ]

theorem orientation_255_identity (z : Root.Vector) :
    u2338 z = ((weightedCenters z 25).1-(weightedCenters z 12).1)*((weightedCenters z 11).2-(weightedCenters z 12).2)-((weightedCenters z 25).2-(weightedCenters z 12).2)*((weightedCenters z 11).1-(weightedCenters z 12).1) := by
  rw [← center12_binding z, ← center25_binding z, ← center11_binding z]
  simp only [u2338, u2337, u2336, u2335, u2330, u2329, u2302, u2301, u615, u613, sub_eq_add_neg, ]

theorem orientation_256_identity (z : Root.Vector) :
    u2344 z = ((weightedCenters z 24).1-(weightedCenters z 25).1)*((weightedCenters z 11).2-(weightedCenters z 25).2)-((weightedCenters z 24).2-(weightedCenters z 25).2)*((weightedCenters z 11).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← center24_binding z, ← center11_binding z]
  simp only [u2344, u2343, u2342, u2341, u2340, u2339, u1428, u1427, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_257_identity (z : Root.Vector) :
    u2348 z = ((weightedCenters z 26).1-(weightedCenters z 12).1)*((weightedCenters z 25).2-(weightedCenters z 12).2)-((weightedCenters z 26).2-(weightedCenters z 12).2)*((weightedCenters z 25).1-(weightedCenters z 12).1) := by
  rw [← center12_binding z, ← center26_binding z, ← center25_binding z]
  simp only [u2348, u2347, u2346, u2345, u2330, u2329, u618, u617, u615, u613, sub_eq_add_neg, ]

theorem orientation_258_identity (z : Root.Vector) :
    u2352 z = ((weightedCenters z 26).1-(weightedCenters z 12).1)*((weightedCenters z 11).2-(weightedCenters z 12).2)-((weightedCenters z 26).2-(weightedCenters z 12).2)*((weightedCenters z 11).1-(weightedCenters z 12).1) := by
  rw [← center12_binding z, ← center26_binding z, ← center11_binding z]
  simp only [u2352, u2351, u2350, u2349, u2302, u2301, u618, u617, u615, u613, sub_eq_add_neg, ]

theorem orientation_259_identity (z : Root.Vector) :
    u2358 z = ((weightedCenters z 25).1-(weightedCenters z 26).1)*((weightedCenters z 11).2-(weightedCenters z 26).2)-((weightedCenters z 25).2-(weightedCenters z 26).2)*((weightedCenters z 11).1-(weightedCenters z 26).1) := by
  rw [← center26_binding z, ← center25_binding z, ← center11_binding z]
  simp only [u2358, u2357, u2356, u2355, u2354, u2353, u1315, u1314, u1306, u1304, sub_eq_add_neg, ]

theorem orientation_260_identity (z : Root.Vector) :
    u2364 z = ((weightedAnchors z 9).1-(weightedCenters z 24).1)*((weightedAnchors z 10).2-(weightedCenters z 24).2)-((weightedAnchors z 9).2-(weightedCenters z 24).2)*((weightedAnchors z 10).1-(weightedCenters z 24).1) := by
  rw [← center24_binding z, ← anchor9_binding z, ← anchor10_binding z]
  simp only [u2364, u2363, u2362, u2361, u2360, u2359, u2278, u2277, u1519, u1517, sub_eq_add_neg, ]

theorem orientation_261_identity (z : Root.Vector) :
    u2370 z = ((weightedAnchors z 9).1-(weightedCenters z 24).1)*((weightedCenters z 10).2-(weightedCenters z 24).2)-((weightedAnchors z 9).2-(weightedCenters z 24).2)*((weightedCenters z 10).1-(weightedCenters z 24).1) := by
  rw [← center24_binding z, ← anchor9_binding z, ← center10_binding z]
  simp only [u2370, u2369, u2368, u2367, u2366, u2365, u2360, u2359, u1519, u1517, sub_eq_add_neg, ]

theorem orientation_262_identity (z : Root.Vector) :
    u2376 z = ((weightedAnchors z 10).1-(weightedAnchors z 9).1)*((weightedCenters z 10).2-(weightedAnchors z 9).2)-((weightedAnchors z 10).2-(weightedAnchors z 9).2)*((weightedCenters z 10).1-(weightedAnchors z 9).1) := by
  rw [← anchor9_binding z, ← anchor10_binding z, ← center10_binding z]
  simp only [u2376, u2375, u2374, u2373, u2372, u2371, u992, u991, u983, u981, sub_eq_add_neg, ]

theorem orientation_263_identity (z : Root.Vector) :
    u2382 z = ((weightedCenters z 24).1-(weightedAnchors z 10).1)*((weightedCenters z 10).2-(weightedAnchors z 10).2)-((weightedCenters z 24).2-(weightedAnchors z 10).2)*((weightedCenters z 10).1-(weightedAnchors z 10).1) := by
  rw [← anchor10_binding z, ← center24_binding z, ← center10_binding z]
  simp only [u2382, u2381, u2380, u2379, u2378, u2377, u1472, u1471, u1003, u1001, sub_eq_add_neg, ]

theorem orientation_264_identity (z : Root.Vector) :
    u2386 z = ((weightedCenters z 11).1-(weightedAnchors z 10).1)*((weightedCenters z 24).2-(weightedAnchors z 10).2)-((weightedCenters z 11).2-(weightedAnchors z 10).2)*((weightedCenters z 24).1-(weightedAnchors z 10).1) := by
  rw [← anchor10_binding z, ← center11_binding z, ← center24_binding z]
  simp only [u2386, u2385, u2384, u2383, u2314, u2313, u1472, u1471, u1003, u1001, sub_eq_add_neg, ]

theorem orientation_265_identity (z : Root.Vector) :
    u2390 z = ((weightedCenters z 11).1-(weightedAnchors z 10).1)*((weightedCenters z 10).2-(weightedAnchors z 10).2)-((weightedCenters z 11).2-(weightedAnchors z 10).2)*((weightedCenters z 10).1-(weightedAnchors z 10).1) := by
  rw [← anchor10_binding z, ← center11_binding z, ← center10_binding z]
  simp only [u2390, u2389, u2388, u2387, u2378, u2377, u2314, u2313, u1003, u1001, sub_eq_add_neg, ]

theorem orientation_266_identity (z : Root.Vector) :
    u2398 z = ((weightedCenters z 24).1-(weightedCenters z 11).1)*((weightedCenters z 10).2-(weightedCenters z 11).2)-((weightedCenters z 24).2-(weightedCenters z 11).2)*((weightedCenters z 10).1-(weightedCenters z 11).1) := by
  rw [← center11_binding z, ← center24_binding z, ← center10_binding z]
  simp only [u2398, u2397, u2396, u2395, u2394, u2393, u2392, u2391, u451, u450, sub_eq_add_neg, ]

theorem orientation_267_identity (z : Root.Vector) :
    u2404 z = ((weightedCenters z 25).1-(weightedCenters z 11).1)*((weightedCenters z 24).2-(weightedCenters z 11).2)-((weightedCenters z 25).2-(weightedCenters z 11).2)*((weightedCenters z 24).1-(weightedCenters z 11).1) := by
  rw [← center11_binding z, ← center25_binding z, ← center24_binding z]
  simp only [u2404, u2403, u2402, u2401, u2400, u2399, u2393, u2392, u2391, u450, sub_eq_add_neg, ]

theorem orientation_268_identity (z : Root.Vector) :
    u2408 z = ((weightedCenters z 25).1-(weightedCenters z 11).1)*((weightedCenters z 10).2-(weightedCenters z 11).2)-((weightedCenters z 25).2-(weightedCenters z 11).2)*((weightedCenters z 10).1-(weightedCenters z 11).1) := by
  rw [← center11_binding z, ← center25_binding z, ← center10_binding z]
  simp only [u2408, u2407, u2406, u2405, u2400, u2399, u2394, u2392, u451, u450, sub_eq_add_neg, ]

theorem orientation_269_identity (z : Root.Vector) :
    u2414 z = ((weightedCenters z 24).1-(weightedCenters z 25).1)*((weightedCenters z 10).2-(weightedCenters z 25).2)-((weightedCenters z 24).2-(weightedCenters z 25).2)*((weightedCenters z 10).1-(weightedCenters z 25).1) := by
  rw [← center25_binding z, ← center24_binding z, ← center10_binding z]
  simp only [u2414, u2413, u2412, u2411, u2410, u2409, u1428, u1427, u1419, u1417, sub_eq_add_neg, ]

theorem orientation_270_identity (z : Root.Vector) :
    u2420 z = ((weightedAnchors z 8).1-(weightedCenters z 24).1)*((weightedAnchors z 9).2-(weightedCenters z 24).2)-((weightedAnchors z 8).2-(weightedCenters z 24).2)*((weightedAnchors z 9).1-(weightedCenters z 24).1) := by
  rw [← center24_binding z, ← anchor8_binding z, ← anchor9_binding z]
  simp only [u2420, u2419, u2418, u2417, u2416, u2415, u2360, u2359, u1519, u1517, sub_eq_add_neg, ]

theorem orientation_271_identity (z : Root.Vector) :
    u2426 z = ((weightedAnchors z 8).1-(weightedCenters z 24).1)*((weightedCenters z 9).2-(weightedCenters z 24).2)-((weightedAnchors z 8).2-(weightedCenters z 24).2)*((weightedCenters z 9).1-(weightedCenters z 24).1) := by
  rw [← center24_binding z, ← anchor8_binding z, ← center9_binding z]
  simp only [u2426, u2425, u2424, u2423, u2422, u2421, u2416, u2415, u1519, u1517, sub_eq_add_neg, ]

theorem orientation_272_identity (z : Root.Vector) :
    u2432 z = ((weightedAnchors z 9).1-(weightedAnchors z 8).1)*((weightedCenters z 9).2-(weightedAnchors z 8).2)-((weightedAnchors z 9).2-(weightedAnchors z 8).2)*((weightedCenters z 9).1-(weightedAnchors z 8).1) := by
  rw [← anchor8_binding z, ← anchor9_binding z, ← center9_binding z]
  simp only [u2432, u2431, u2430, u2429, u2428, u2427, u972, u965, u955, u945, sub_eq_add_neg, ]

theorem orientation_273_identity (z : Root.Vector) :
    u2438 z = ((weightedCenters z 24).1-(weightedAnchors z 9).1)*((weightedCenters z 9).2-(weightedAnchors z 9).2)-((weightedCenters z 24).2-(weightedAnchors z 9).2)*((weightedCenters z 9).1-(weightedAnchors z 9).1) := by
  rw [← anchor9_binding z, ← center24_binding z, ← center9_binding z]
  simp only [u2438, u2437, u2436, u2435, u2434, u2433, u1462, u1433, u983, u981, sub_eq_add_neg, ]

theorem orientation_274_identity (z : Root.Vector) :
    u2442 z = ((weightedCenters z 10).1-(weightedAnchors z 9).1)*((weightedCenters z 24).2-(weightedAnchors z 9).2)-((weightedCenters z 10).2-(weightedAnchors z 9).2)*((weightedCenters z 24).1-(weightedAnchors z 9).1) := by
  rw [← anchor9_binding z, ← center10_binding z, ← center24_binding z]
  simp only [u2442, u2441, u2440, u2439, u2372, u2371, u1462, u1433, u983, u981, sub_eq_add_neg, ]

theorem orientation_275_identity (z : Root.Vector) :
    u2446 z = ((weightedCenters z 10).1-(weightedAnchors z 9).1)*((weightedCenters z 9).2-(weightedAnchors z 9).2)-((weightedCenters z 10).2-(weightedAnchors z 9).2)*((weightedCenters z 9).1-(weightedAnchors z 9).1) := by
  rw [← anchor9_binding z, ← center10_binding z, ← center9_binding z]
  simp only [u2446, u2445, u2444, u2443, u2434, u2433, u2372, u2371, u983, u981, sub_eq_add_neg, ]

theorem orientation_276_identity (z : Root.Vector) :
    u2454 z = ((weightedCenters z 24).1-(weightedCenters z 10).1)*((weightedCenters z 9).2-(weightedCenters z 10).2)-((weightedCenters z 24).2-(weightedCenters z 10).2)*((weightedCenters z 9).1-(weightedCenters z 10).1) := by
  rw [← center10_binding z, ← center24_binding z, ← center9_binding z]
  simp only [u2454, u2453, u2452, u2451, u2450, u2449, u2448, u2447, u578, u576, sub_eq_add_neg, ]

theorem orientation_277_identity (z : Root.Vector) :
    u2458 z = ((weightedCenters z 23).1-(weightedCenters z 24).1)*((weightedAnchors z 8).2-(weightedCenters z 24).2)-((weightedCenters z 23).2-(weightedCenters z 24).2)*((weightedAnchors z 8).1-(weightedCenters z 24).1) := by
  rw [← center24_binding z, ← center23_binding z, ← anchor8_binding z]
  simp only [u2458, u2457, u2456, u2455, u2416, u2415, u1522, u1521, u1519, u1517, sub_eq_add_neg, ]

theorem orientation_278_identity (z : Root.Vector) :
    u2462 z = ((weightedCenters z 23).1-(weightedCenters z 24).1)*((weightedCenters z 9).2-(weightedCenters z 24).2)-((weightedCenters z 23).2-(weightedCenters z 24).2)*((weightedCenters z 9).1-(weightedCenters z 24).1) := by
  rw [← center24_binding z, ← center23_binding z, ← center9_binding z]
  simp only [u2462, u2461, u2460, u2459, u2422, u2421, u1522, u1521, u1519, u1517, sub_eq_add_neg, ]

theorem orientation_279_identity (z : Root.Vector) :
    u2468 z = ((weightedAnchors z 8).1-(weightedCenters z 23).1)*((weightedCenters z 9).2-(weightedCenters z 23).2)-((weightedAnchors z 8).2-(weightedCenters z 23).2)*((weightedCenters z 9).1-(weightedCenters z 23).1) := by
  rw [← center23_binding z, ← anchor8_binding z, ← center9_binding z]
  simp only [u2468, u2467, u2466, u2465, u2464, u2463, u2421, u2415, u1573, u1517, sub_eq_add_neg, ]

theorem orientation_280_identity (z : Root.Vector) :
    u2473 z = ((weightedAnchors z 7).1-(weightedCenters z 23).1)*((weightedAnchors z 8).2-(weightedCenters z 23).2)-((weightedAnchors z 7).2-(weightedCenters z 23).2)*((weightedAnchors z 8).1-(weightedCenters z 23).1) := by
  rw [← center23_binding z, ← anchor7_binding z, ← anchor8_binding z]
  simp only [u2473, u2472, u2471, u2470, u2469, u2463, u2415, u1573, u1517, sub_eq_add_neg, ]

theorem orientation_281_identity (z : Root.Vector) :
    u2479 z = ((weightedAnchors z 7).1-(weightedCenters z 23).1)*((weightedCenters z 8).2-(weightedCenters z 23).2)-((weightedAnchors z 7).2-(weightedCenters z 23).2)*((weightedCenters z 8).1-(weightedCenters z 23).1) := by
  rw [← center23_binding z, ← anchor7_binding z, ← center8_binding z]
  simp only [u2479, u2478, u2477, u2476, u2475, u2474, u2469, u2415, u1573, u1517, sub_eq_add_neg, ]

theorem orientation_282_identity (z : Root.Vector) :
    u2485 z = ((weightedAnchors z 8).1-(weightedAnchors z 7).1)*((weightedCenters z 8).2-(weightedAnchors z 7).2)-((weightedAnchors z 8).2-(weightedAnchors z 7).2)*((weightedCenters z 8).1-(weightedAnchors z 7).1) := by
  rw [← anchor7_binding z, ← anchor8_binding z, ← center8_binding z]
  simp only [u2485, u2484, u2483, u2482, u2481, u2480, u948, u947, u946, u945, sub_eq_add_neg, ]

theorem orientation_283_identity (z : Root.Vector) :
    u2490 z = ((weightedCenters z 23).1-(weightedAnchors z 8).1)*((weightedCenters z 8).2-(weightedAnchors z 8).2)-((weightedCenters z 23).2-(weightedAnchors z 8).2)*((weightedCenters z 8).1-(weightedAnchors z 8).1) := by
  rw [← anchor8_binding z, ← center23_binding z, ← center8_binding z]
  simp only [u2490, u2489, u2488, u2487, u2486, u2480, u1536, u1439, u965, u945, sub_eq_add_neg, ]

theorem orientation_284_identity (z : Root.Vector) :
    u2494 z = ((weightedCenters z 9).1-(weightedAnchors z 8).1)*((weightedCenters z 23).2-(weightedAnchors z 8).2)-((weightedCenters z 9).2-(weightedAnchors z 8).2)*((weightedCenters z 23).1-(weightedAnchors z 8).1) := by
  rw [← anchor8_binding z, ← center9_binding z, ← center23_binding z]
  simp only [u2494, u2493, u2492, u2491, u2428, u2427, u1536, u1439, u965, u945, sub_eq_add_neg, ]

theorem orientation_285_identity (z : Root.Vector) :
    u2498 z = ((weightedCenters z 9).1-(weightedAnchors z 8).1)*((weightedCenters z 8).2-(weightedAnchors z 8).2)-((weightedCenters z 9).2-(weightedAnchors z 8).2)*((weightedCenters z 8).1-(weightedAnchors z 8).1) := by
  rw [← anchor8_binding z, ← center9_binding z, ← center8_binding z]
  simp only [u2498, u2497, u2496, u2495, u2486, u2480, u2428, u2427, u965, u945, sub_eq_add_neg, ]

theorem orientation_286_identity (z : Root.Vector) :
    u2505 z = ((weightedCenters z 23).1-(weightedCenters z 9).1)*((weightedCenters z 8).2-(weightedCenters z 9).2)-((weightedCenters z 23).2-(weightedCenters z 9).2)*((weightedCenters z 8).1-(weightedCenters z 9).1) := by
  rw [← center9_binding z, ← center23_binding z, ← center8_binding z]
  simp only [u2505, u2504, u2503, u2502, u2501, u2500, u2499, u504, u501, u500, sub_eq_add_neg, ]

theorem orientation_287_identity (z : Root.Vector) :
    u2510 z = ((weightedCenters z 24).1-(weightedCenters z 9).1)*((weightedCenters z 23).2-(weightedCenters z 9).2)-((weightedCenters z 24).2-(weightedCenters z 9).2)*((weightedCenters z 23).1-(weightedCenters z 9).1) := by
  rw [← center9_binding z, ← center24_binding z, ← center23_binding z]
  simp only [u2510, u2509, u2508, u2507, u2506, u2500, u2499, u504, u500, sub_eq_add_neg, ]

theorem orientation_288_identity (z : Root.Vector) :
    u2513 z = ((weightedCenters z 24).1-(weightedCenters z 9).1)*((weightedCenters z 8).2-(weightedCenters z 9).2)-((weightedCenters z 24).2-(weightedCenters z 9).2)*((weightedCenters z 8).1-(weightedCenters z 9).1) := by
  rw [← center9_binding z, ← center24_binding z, ← center8_binding z]
  simp only [u2513, u2512, u2511, u2506, u2502, u2501, u2499, u504, u501, u500, sub_eq_add_neg, ]

theorem orientation_289_identity (z : Root.Vector) :
    u2518 z = ((weightedCenters z 23).1-(weightedCenters z 24).1)*((weightedCenters z 8).2-(weightedCenters z 24).2)-((weightedCenters z 23).2-(weightedCenters z 24).2)*((weightedCenters z 8).1-(weightedCenters z 24).1) := by
  rw [← center24_binding z, ← center23_binding z, ← center8_binding z]
  simp only [u2518, u2517, u2516, u2515, u2514, u2474, u1522, u1521, u1519, u1517, sub_eq_add_neg, ]

theorem orientation_290_identity (z : Root.Vector) :
    u2526 z = ((weightedAnchors z 6).1-(weightedCenters z 22).1)*((weightedAnchors z 7).2-(weightedCenters z 22).2)-((weightedAnchors z 6).2-(weightedCenters z 22).2)*((weightedAnchors z 7).1-(weightedCenters z 22).1) := by
  rw [← center22_binding z, ← anchor6_binding z, ← anchor7_binding z]
  simp only [u2526, u2525, u2524, u2523, u2522, u2521, u2520, u2519, u1686, u1684, sub_eq_add_neg, ]

theorem orientation_291_identity (z : Root.Vector) :
    u2532 z = ((weightedAnchors z 6).1-(weightedCenters z 22).1)*((weightedCenters z 7).2-(weightedCenters z 22).2)-((weightedAnchors z 6).2-(weightedCenters z 22).2)*((weightedCenters z 7).1-(weightedCenters z 22).1) := by
  rw [← center22_binding z, ← anchor6_binding z, ← center7_binding z]
  simp only [u2532, u2531, u2530, u2529, u2528, u2527, u2520, u2519, u1686, u1684, sub_eq_add_neg, ]

theorem orientation_292_identity (z : Root.Vector) :
    u2537 z = ((weightedAnchors z 7).1-(weightedAnchors z 6).1)*((weightedCenters z 7).2-(weightedAnchors z 6).2)-((weightedAnchors z 7).2-(weightedAnchors z 6).2)*((weightedCenters z 7).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← anchor7_binding z, ← center7_binding z]
  simp only [u2537, u2536, u2535, u2534, u2533, u2433, u1445, u1371, u1032, u981, sub_eq_add_neg, ]

theorem orientation_293_identity (z : Root.Vector) :
    u2542 z = ((weightedCenters z 22).1-(weightedAnchors z 7).1)*((weightedCenters z 7).2-(weightedAnchors z 7).2)-((weightedCenters z 22).2-(weightedAnchors z 7).2)*((weightedCenters z 7).1-(weightedAnchors z 7).1) := by
  rw [← anchor7_binding z, ← center22_binding z, ← center7_binding z]
  simp only [u2542, u2541, u2540, u2539, u2538, u2427, u1653, u1652, u947, u945, sub_eq_add_neg, ]

theorem orientation_294_identity (z : Root.Vector) :
    u2546 z = ((weightedCenters z 23).1-(weightedAnchors z 7).1)*((weightedCenters z 7).2-(weightedAnchors z 7).2)-((weightedCenters z 23).2-(weightedAnchors z 7).2)*((weightedCenters z 7).1-(weightedAnchors z 7).1) := by
  rw [← anchor7_binding z, ← center23_binding z, ← center7_binding z]
  simp only [u2546, u2545, u2544, u2543, u2538, u2427, u1529, u1439, u947, u945, sub_eq_add_neg, ]

theorem orientation_295_identity (z : Root.Vector) :
    u2551 z = ((weightedCenters z 22).1-(weightedCenters z 23).1)*((weightedCenters z 7).2-(weightedCenters z 23).2)-((weightedCenters z 22).2-(weightedCenters z 23).2)*((weightedCenters z 7).1-(weightedCenters z 23).1) := by
  rw [← center23_binding z, ← center22_binding z, ← center7_binding z]
  simp only [u2551, u2550, u2549, u2548, u2547, u2421, u1582, u1581, u1573, u1517, sub_eq_add_neg, ]

theorem orientation_296_identity (z : Root.Vector) :
    u2555 z = ((weightedCenters z 8).1-(weightedAnchors z 7).1)*((weightedCenters z 23).2-(weightedAnchors z 7).2)-((weightedCenters z 8).2-(weightedAnchors z 7).2)*((weightedCenters z 23).1-(weightedAnchors z 7).1) := by
  rw [← anchor7_binding z, ← center8_binding z, ← center23_binding z]
  simp only [u2555, u2554, u2553, u2552, u2481, u2480, u1529, u1439, u947, u945, sub_eq_add_neg, ]

theorem orientation_297_identity (z : Root.Vector) :
    u2559 z = ((weightedCenters z 8).1-(weightedAnchors z 7).1)*((weightedCenters z 7).2-(weightedAnchors z 7).2)-((weightedCenters z 8).2-(weightedAnchors z 7).2)*((weightedCenters z 7).1-(weightedAnchors z 7).1) := by
  rw [← anchor7_binding z, ← center8_binding z, ← center7_binding z]
  simp only [u2559, u2558, u2557, u2556, u2538, u2481, u2480, u2427, u947, u945, sub_eq_add_neg, ]

theorem orientation_298_identity (z : Root.Vector) :
    u2565 z = ((weightedCenters z 23).1-(weightedCenters z 8).1)*((weightedCenters z 7).2-(weightedCenters z 8).2)-((weightedCenters z 23).2-(weightedCenters z 8).2)*((weightedCenters z 7).1-(weightedCenters z 8).1) := by
  rw [← center8_binding z, ← center23_binding z, ← center7_binding z]
  simp only [u2565, u2564, u2563, u2562, u2561, u2560, u538, u536, u535, u534, sub_eq_add_neg, ]

theorem orientation_299_identity (z : Root.Vector) :
    u2569 z = ((weightedCenters z 21).1-(weightedCenters z 22).1)*((weightedAnchors z 6).2-(weightedCenters z 22).2)-((weightedCenters z 21).2-(weightedCenters z 22).2)*((weightedAnchors z 6).1-(weightedCenters z 22).1) := by
  rw [← center22_binding z, ← center21_binding z, ← anchor6_binding z]
  simp only [u2569, u2568, u2567, u2566, u2520, u2519, u1688, u1686, u1685, u1684, sub_eq_add_neg, ]

theorem orientation_300_identity (z : Root.Vector) :
    u2573 z = ((weightedCenters z 21).1-(weightedCenters z 22).1)*((weightedCenters z 7).2-(weightedCenters z 22).2)-((weightedCenters z 21).2-(weightedCenters z 22).2)*((weightedCenters z 7).1-(weightedCenters z 22).1) := by
  rw [← center22_binding z, ← center21_binding z, ← center7_binding z]
  simp only [u2573, u2572, u2571, u2570, u2528, u2527, u1688, u1686, u1685, u1684, sub_eq_add_neg, ]

theorem orientation_301_identity (z : Root.Vector) :
    u2580 z = ((weightedAnchors z 6).1-(weightedCenters z 21).1)*((weightedCenters z 7).2-(weightedCenters z 21).2)-((weightedAnchors z 6).2-(weightedCenters z 21).2)*((weightedCenters z 7).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← anchor6_binding z, ← center7_binding z]
  simp only [u2580, u2579, u2578, u2577, u2576, u2575, u2574, u1782, u1305, u1304, sub_eq_add_neg, ]

theorem orientation_302_identity (z : Root.Vector) :
    u2585 z = ((weightedAnchors z 5).1-(weightedCenters z 21).1)*((weightedAnchors z 6).2-(weightedCenters z 21).2)-((weightedAnchors z 5).2-(weightedCenters z 21).2)*((weightedAnchors z 6).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← anchor5_binding z, ← anchor6_binding z]
  simp only [u2585, u2584, u2583, u2582, u2581, u2574, u1782, u1387, u1305, u1304, sub_eq_add_neg, ]

theorem orientation_303_identity (z : Root.Vector) :
    u2589 z = ((weightedAnchors z 5).1-(weightedCenters z 21).1)*((weightedCenters z 7).2-(weightedCenters z 21).2)-((weightedAnchors z 5).2-(weightedCenters z 21).2)*((weightedCenters z 7).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← anchor5_binding z, ← center7_binding z]
  simp only [u2589, u2588, u2587, u2586, u2581, u2576, u2575, u1782, u1387, u1304, sub_eq_add_neg, ]

theorem orientation_304_identity (z : Root.Vector) :
    u2595 z = ((weightedAnchors z 6).1-(weightedAnchors z 5).1)*((weightedCenters z 7).2-(weightedAnchors z 5).2)-((weightedAnchors z 6).2-(weightedAnchors z 5).2)*((weightedCenters z 7).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← anchor6_binding z, ← center7_binding z]
  simp only [u2595, u2594, u2593, u2592, u2591, u2590, u1289, u1288, u1057, u1055, sub_eq_add_neg, ]

theorem orientation_305_identity (z : Root.Vector) :
    u2603 z = ((weightedCenters z 21).1-(weightedCenters z 7).1)*((weightedAnchors z 5).2-(weightedCenters z 7).2)-((weightedCenters z 21).2-(weightedCenters z 7).2)*((weightedAnchors z 5).1-(weightedCenters z 7).1) := by
  rw [← center7_binding z, ← center21_binding z, ← anchor5_binding z]
  simp only [u2603, u2602, u2601, u2600, u2599, u2598, u2597, u2596, u502, u500, sub_eq_add_neg, ]

theorem orientation_306_identity (z : Root.Vector) :
    u2609 z = ((weightedCenters z 21).1-(weightedCenters z 7).1)*((weightedCenters z 6).2-(weightedCenters z 7).2)-((weightedCenters z 21).2-(weightedCenters z 7).2)*((weightedCenters z 6).1-(weightedCenters z 7).1) := by
  rw [← center7_binding z, ← center21_binding z, ← center6_binding z]
  simp only [u2609, u2608, u2607, u2606, u2605, u2604, u2597, u2596, u502, u500, sub_eq_add_neg, ]

theorem orientation_307_identity (z : Root.Vector) :
    u2615 z = ((weightedAnchors z 5).1-(weightedCenters z 21).1)*((weightedCenters z 6).2-(weightedCenters z 21).2)-((weightedAnchors z 5).2-(weightedCenters z 21).2)*((weightedCenters z 6).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← anchor5_binding z, ← center6_binding z]
  simp only [u2615, u2614, u2613, u2612, u2611, u2610, u2581, u1782, u1387, u1304, sub_eq_add_neg, ]

theorem orientation_308_identity (z : Root.Vector) :
    u2621 z = ((weightedCenters z 7).1-(weightedAnchors z 5).1)*((weightedCenters z 6).2-(weightedAnchors z 5).2)-((weightedCenters z 7).2-(weightedAnchors z 5).2)*((weightedCenters z 6).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← center7_binding z, ← center6_binding z]
  simp only [u2621, u2620, u2619, u2618, u2617, u2616, u2591, u2590, u1057, u1055, sub_eq_add_neg, ]

theorem orientation_309_identity (z : Root.Vector) :
    u2625 z = ((weightedAnchors z 6).1-(weightedAnchors z 5).1)*((weightedCenters z 6).2-(weightedAnchors z 5).2)-((weightedAnchors z 6).2-(weightedAnchors z 5).2)*((weightedCenters z 6).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← anchor6_binding z, ← center6_binding z]
  simp only [u2625, u2624, u2623, u2622, u2617, u2616, u1289, u1288, u1057, u1055, sub_eq_add_neg, ]

theorem orientation_310_identity (z : Root.Vector) :
    u2630 z = ((weightedCenters z 7).1-(weightedAnchors z 6).1)*((weightedCenters z 6).2-(weightedAnchors z 6).2)-((weightedCenters z 7).2-(weightedAnchors z 6).2)*((weightedCenters z 6).1-(weightedAnchors z 6).1) := by
  rw [← anchor6_binding z, ← center7_binding z, ← center6_binding z]
  simp only [u2630, u2629, u2628, u2627, u2626, u2533, u2433, u2371, u1032, u981, sub_eq_add_neg, ]

theorem orientation_311_identity (z : Root.Vector) :
    u2636 z = ((weightedCenters z 22).1-(weightedCenters z 7).1)*((weightedCenters z 21).2-(weightedCenters z 7).2)-((weightedCenters z 22).2-(weightedCenters z 7).2)*((weightedCenters z 21).1-(weightedCenters z 7).1) := by
  rw [← center7_binding z, ← center22_binding z, ← center21_binding z]
  simp only [u2636, u2635, u2634, u2633, u2632, u2631, u2597, u2596, u502, u500, sub_eq_add_neg, ]

theorem orientation_312_identity (z : Root.Vector) :
    u2640 z = ((weightedCenters z 22).1-(weightedCenters z 7).1)*((weightedCenters z 6).2-(weightedCenters z 7).2)-((weightedCenters z 22).2-(weightedCenters z 7).2)*((weightedCenters z 6).1-(weightedCenters z 7).1) := by
  rw [← center7_binding z, ← center22_binding z, ← center6_binding z]
  simp only [u2640, u2639, u2638, u2637, u2632, u2631, u2605, u2604, u502, u500, sub_eq_add_neg, ]

theorem orientation_313_identity (z : Root.Vector) :
    u2646 z = ((weightedCenters z 21).1-(weightedCenters z 22).1)*((weightedCenters z 6).2-(weightedCenters z 22).2)-((weightedCenters z 21).2-(weightedCenters z 22).2)*((weightedCenters z 6).1-(weightedCenters z 22).1) := by
  rw [← center22_binding z, ← center21_binding z, ← center6_binding z]
  simp only [u2646, u2645, u2644, u2643, u2642, u2641, u1688, u1686, u1685, u1684, sub_eq_add_neg, ]

theorem orientation_314_identity (z : Root.Vector) :
    u2650 z = ((weightedCenters z 23).1-(weightedCenters z 7).1)*((weightedCenters z 22).2-(weightedCenters z 7).2)-((weightedCenters z 23).2-(weightedCenters z 7).2)*((weightedCenters z 22).1-(weightedCenters z 7).1) := by
  rw [← center7_binding z, ← center23_binding z, ← center22_binding z]
  simp only [u2650, u2649, u2648, u2647, u2632, u2631, u505, u504, u502, u500, sub_eq_add_neg, ]

theorem orientation_315_identity (z : Root.Vector) :
    u2654 z = ((weightedCenters z 23).1-(weightedCenters z 7).1)*((weightedCenters z 6).2-(weightedCenters z 7).2)-((weightedCenters z 23).2-(weightedCenters z 7).2)*((weightedCenters z 6).1-(weightedCenters z 7).1) := by
  rw [← center7_binding z, ← center23_binding z, ← center6_binding z]
  simp only [u2654, u2653, u2652, u2651, u2605, u2604, u505, u504, u502, u500, sub_eq_add_neg, ]

theorem orientation_316_identity (z : Root.Vector) :
    u2659 z = ((weightedCenters z 22).1-(weightedCenters z 23).1)*((weightedCenters z 6).2-(weightedCenters z 23).2)-((weightedCenters z 22).2-(weightedCenters z 23).2)*((weightedCenters z 6).1-(weightedCenters z 23).1) := by
  rw [← center23_binding z, ← center22_binding z, ← center6_binding z]
  simp only [u2659, u2658, u2657, u2656, u2655, u2365, u1582, u1581, u1573, u1517, sub_eq_add_neg, ]

theorem orientation_317_identity (z : Root.Vector) :
    u2664 z = ((weightedAnchors z 4).1-(weightedCenters z 21).1)*((weightedAnchors z 5).2-(weightedCenters z 21).2)-((weightedAnchors z 4).2-(weightedCenters z 21).2)*((weightedAnchors z 5).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← anchor4_binding z, ← anchor5_binding z]
  simp only [u2664, u2663, u2662, u2661, u2660, u2581, u1782, u1387, u1308, u1304, sub_eq_add_neg, ]

theorem orientation_318_identity (z : Root.Vector) :
    u2669 z = ((weightedAnchors z 4).1-(weightedCenters z 21).1)*((weightedCenters z 5).2-(weightedCenters z 21).2)-((weightedAnchors z 4).2-(weightedCenters z 21).2)*((weightedCenters z 5).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← anchor4_binding z, ← center5_binding z]
  simp only [u2669, u2668, u2667, u2666, u2665, u2660, u2353, u1782, u1308, u1304, sub_eq_add_neg, ]

theorem orientation_319_identity (z : Root.Vector) :
    u2674 z = ((weightedAnchors z 5).1-(weightedAnchors z 4).1)*((weightedCenters z 5).2-(weightedAnchors z 4).2)-((weightedAnchors z 5).2-(weightedAnchors z 4).2)*((weightedCenters z 5).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← anchor5_binding z, ← center5_binding z]
  simp only [u2674, u2673, u2672, u2671, u2670, u2323, u1273, u1080, u1049, u1021, sub_eq_add_neg, ]

theorem orientation_320_identity (z : Root.Vector) :
    u2680 z = ((weightedCenters z 21).1-(weightedAnchors z 5).1)*((weightedCenters z 5).2-(weightedAnchors z 5).2)-((weightedCenters z 21).2-(weightedAnchors z 5).2)*((weightedCenters z 5).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← center21_binding z, ← center5_binding z]
  simp only [u2680, u2679, u2678, u2677, u2676, u2675, u1695, u1282, u1057, u1055, sub_eq_add_neg, ]

theorem orientation_321_identity (z : Root.Vector) :
    u2684 z = ((weightedCenters z 6).1-(weightedAnchors z 5).1)*((weightedCenters z 21).2-(weightedAnchors z 5).2)-((weightedCenters z 6).2-(weightedAnchors z 5).2)*((weightedCenters z 21).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← center6_binding z, ← center21_binding z]
  simp only [u2684, u2683, u2682, u2681, u2617, u2616, u1695, u1282, u1057, u1055, sub_eq_add_neg, ]

theorem orientation_322_identity (z : Root.Vector) :
    u2688 z = ((weightedCenters z 6).1-(weightedAnchors z 5).1)*((weightedCenters z 5).2-(weightedAnchors z 5).2)-((weightedCenters z 6).2-(weightedAnchors z 5).2)*((weightedCenters z 5).1-(weightedAnchors z 5).1) := by
  rw [← anchor5_binding z, ← center6_binding z, ← center5_binding z]
  simp only [u2688, u2687, u2686, u2685, u2676, u2675, u2617, u2616, u1057, u1055, sub_eq_add_neg, ]

theorem orientation_323_identity (z : Root.Vector) :
    u2696 z = ((weightedCenters z 21).1-(weightedCenters z 6).1)*((weightedCenters z 5).2-(weightedCenters z 6).2)-((weightedCenters z 21).2-(weightedCenters z 6).2)*((weightedCenters z 5).1-(weightedCenters z 6).1) := by
  rw [← center6_binding z, ← center21_binding z, ← center5_binding z]
  simp only [u2696, u2695, u2694, u2693, u2692, u2691, u2690, u2689, u577, u576, sub_eq_add_neg, ]

theorem orientation_324_identity (z : Root.Vector) :
    u2702 z = ((weightedCenters z 22).1-(weightedCenters z 6).1)*((weightedCenters z 21).2-(weightedCenters z 6).2)-((weightedCenters z 22).2-(weightedCenters z 6).2)*((weightedCenters z 21).1-(weightedCenters z 6).1) := by
  rw [← center6_binding z, ← center22_binding z, ← center21_binding z]
  simp only [u2702, u2701, u2700, u2699, u2698, u2697, u2691, u2690, u2689, u576, sub_eq_add_neg, ]

theorem orientation_325_identity (z : Root.Vector) :
    u2706 z = ((weightedCenters z 22).1-(weightedCenters z 6).1)*((weightedCenters z 5).2-(weightedCenters z 6).2)-((weightedCenters z 22).2-(weightedCenters z 6).2)*((weightedCenters z 5).1-(weightedCenters z 6).1) := by
  rw [← center6_binding z, ← center22_binding z, ← center5_binding z]
  simp only [u2706, u2705, u2704, u2703, u2698, u2697, u2692, u2690, u577, u576, sub_eq_add_neg, ]

theorem orientation_326_identity (z : Root.Vector) :
    u2712 z = ((weightedCenters z 21).1-(weightedCenters z 22).1)*((weightedCenters z 5).2-(weightedCenters z 22).2)-((weightedCenters z 21).2-(weightedCenters z 22).2)*((weightedCenters z 5).1-(weightedCenters z 22).1) := by
  rw [← center22_binding z, ← center21_binding z, ← center5_binding z]
  simp only [u2712, u2711, u2710, u2709, u2708, u2707, u1688, u1686, u1685, u1684, sub_eq_add_neg, ]

theorem orientation_327_identity (z : Root.Vector) :
    u2717 z = ((weightedAnchors z 3).1-(weightedCenters z 21).1)*((weightedAnchors z 4).2-(weightedCenters z 21).2)-((weightedAnchors z 3).2-(weightedCenters z 21).2)*((weightedAnchors z 4).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← anchor3_binding z, ← anchor4_binding z]
  simp only [u2717, u2716, u2715, u2714, u2713, u2660, u1782, u1658, u1308, u1304, sub_eq_add_neg, ]

theorem orientation_328_identity (z : Root.Vector) :
    u2722 z = ((weightedAnchors z 3).1-(weightedCenters z 21).1)*((weightedCenters z 4).2-(weightedCenters z 21).2)-((weightedAnchors z 3).2-(weightedCenters z 21).2)*((weightedCenters z 4).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← anchor3_binding z, ← center4_binding z]
  simp only [u2722, u2721, u2720, u2719, u2718, u2713, u2240, u1782, u1658, u1304, sub_eq_add_neg, ]

theorem orientation_329_identity (z : Root.Vector) :
    u2727 z = ((weightedAnchors z 4).1-(weightedAnchors z 3).1)*((weightedCenters z 4).2-(weightedAnchors z 3).2)-((weightedAnchors z 4).2-(weightedAnchors z 3).2)*((weightedCenters z 4).1-(weightedAnchors z 3).1) := by
  rw [← anchor3_binding z, ← anchor4_binding z, ← center4_binding z]
  simp only [u2727, u2726, u2725, u2724, u2723, u2230, u1260, u1185, u1177, u1111, sub_eq_add_neg, ]

theorem orientation_330_identity (z : Root.Vector) :
    u2732 z = ((weightedCenters z 21).1-(weightedAnchors z 4).1)*((weightedCenters z 4).2-(weightedAnchors z 4).2)-((weightedCenters z 21).2-(weightedAnchors z 4).2)*((weightedCenters z 4).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← center21_binding z, ← center4_binding z]
  simp only [u2732, u2731, u2730, u2729, u2728, u2224, u1673, u1198, u1080, u1021, sub_eq_add_neg, ]

theorem orientation_331_identity (z : Root.Vector) :
    u2736 z = ((weightedCenters z 5).1-(weightedAnchors z 4).1)*((weightedCenters z 21).2-(weightedAnchors z 4).2)-((weightedCenters z 5).2-(weightedAnchors z 4).2)*((weightedCenters z 21).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← center5_binding z, ← center21_binding z]
  simp only [u2736, u2735, u2734, u2733, u2670, u2323, u1673, u1198, u1080, u1021, sub_eq_add_neg, ]

theorem orientation_332_identity (z : Root.Vector) :
    u2740 z = ((weightedCenters z 5).1-(weightedAnchors z 4).1)*((weightedCenters z 4).2-(weightedAnchors z 4).2)-((weightedCenters z 5).2-(weightedAnchors z 4).2)*((weightedCenters z 4).1-(weightedAnchors z 4).1) := by
  rw [← anchor4_binding z, ← center5_binding z, ← center4_binding z]
  simp only [u2740, u2739, u2738, u2737, u2728, u2670, u2323, u2224, u1080, u1021, sub_eq_add_neg, ]

theorem orientation_333_identity (z : Root.Vector) :
    u2748 z = ((weightedCenters z 21).1-(weightedCenters z 5).1)*((weightedCenters z 4).2-(weightedCenters z 5).2)-((weightedCenters z 21).2-(weightedCenters z 5).2)*((weightedCenters z 4).1-(weightedCenters z 5).1) := by
  rw [← center5_binding z, ← center21_binding z, ← center4_binding z]
  simp only [u2748, u2747, u2746, u2745, u2744, u2743, u2742, u2741, u452, u450, sub_eq_add_neg, ]

theorem orientation_334_identity (z : Root.Vector) :
    u2752 z = ((weightedCenters z 20).1-(weightedCenters z 21).1)*((weightedAnchors z 3).2-(weightedCenters z 21).2)-((weightedCenters z 20).2-(weightedCenters z 21).2)*((weightedAnchors z 3).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← center20_binding z, ← anchor3_binding z]
  simp only [u2752, u2751, u2750, u2749, u2713, u1784, u1782, u1741, u1658, u1304, sub_eq_add_neg, ]

theorem orientation_335_identity (z : Root.Vector) :
    u2756 z = ((weightedCenters z 20).1-(weightedCenters z 21).1)*((weightedCenters z 4).2-(weightedCenters z 21).2)-((weightedCenters z 20).2-(weightedCenters z 21).2)*((weightedCenters z 4).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← center20_binding z, ← center4_binding z]
  simp only [u2756, u2755, u2754, u2753, u2718, u2240, u1784, u1782, u1741, u1304, sub_eq_add_neg, ]

theorem orientation_336_identity (z : Root.Vector) :
    u2764 z = ((weightedAnchors z 3).1-(weightedCenters z 20).1)*((weightedCenters z 4).2-(weightedCenters z 20).2)-((weightedAnchors z 3).2-(weightedCenters z 20).2)*((weightedCenters z 4).1-(weightedCenters z 20).1) := by
  rw [← center20_binding z, ← anchor3_binding z, ← center4_binding z]
  simp only [u2764, u2763, u2762, u2761, u2760, u2759, u2758, u2757, u1807, u1805, sub_eq_add_neg, ]

theorem orientation_337_identity (z : Root.Vector) :
    u2770 z = ((weightedAnchors z 2).1-(weightedCenters z 20).1)*((weightedAnchors z 3).2-(weightedCenters z 20).2)-((weightedAnchors z 2).2-(weightedCenters z 20).2)*((weightedAnchors z 3).1-(weightedCenters z 20).1) := by
  rw [← center20_binding z, ← anchor2_binding z, ← anchor3_binding z]
  simp only [u2770, u2769, u2768, u2767, u2766, u2765, u2758, u2757, u1807, u1805, sub_eq_add_neg, ]

theorem orientation_338_identity (z : Root.Vector) :
    u2776 z = ((weightedAnchors z 2).1-(weightedCenters z 20).1)*((weightedCenters z 3).2-(weightedCenters z 20).2)-((weightedAnchors z 2).2-(weightedCenters z 20).2)*((weightedCenters z 3).1-(weightedCenters z 20).1) := by
  rw [← center20_binding z, ← anchor2_binding z, ← center3_binding z]
  simp only [u2776, u2775, u2774, u2773, u2772, u2771, u2766, u2765, u1807, u1805, sub_eq_add_neg, ]

theorem orientation_339_identity (z : Root.Vector) :
    u2782 z = ((weightedAnchors z 3).1-(weightedAnchors z 2).1)*((weightedCenters z 3).2-(weightedAnchors z 2).2)-((weightedAnchors z 3).2-(weightedAnchors z 2).2)*((weightedCenters z 3).1-(weightedAnchors z 2).1) := by
  rw [← anchor2_binding z, ← anchor3_binding z, ← center3_binding z]
  simp only [u2782, u2781, u2780, u2779, u2778, u2777, u1162, u1161, u1135, u1131, sub_eq_add_neg, ]

theorem orientation_340_identity (z : Root.Vector) :
    u2788 z = ((weightedCenters z 20).1-(weightedAnchors z 3).1)*((weightedCenters z 3).2-(weightedAnchors z 3).2)-((weightedCenters z 20).2-(weightedAnchors z 3).2)*((weightedCenters z 3).1-(weightedAnchors z 3).1) := by
  rw [← anchor3_binding z, ← center20_binding z, ← center3_binding z]
  simp only [u2788, u2787, u2786, u2785, u2784, u2783, u1754, u1753, u1177, u1111, sub_eq_add_neg, ]

theorem orientation_341_identity (z : Root.Vector) :
    u2792 z = ((weightedCenters z 4).1-(weightedAnchors z 3).1)*((weightedCenters z 20).2-(weightedAnchors z 3).2)-((weightedCenters z 4).2-(weightedAnchors z 3).2)*((weightedCenters z 20).1-(weightedAnchors z 3).1) := by
  rw [← anchor3_binding z, ← center4_binding z, ← center20_binding z]
  simp only [u2792, u2791, u2790, u2789, u2723, u2230, u1754, u1753, u1177, u1111, sub_eq_add_neg, ]

theorem orientation_342_identity (z : Root.Vector) :
    u2796 z = ((weightedCenters z 4).1-(weightedAnchors z 3).1)*((weightedCenters z 3).2-(weightedAnchors z 3).2)-((weightedCenters z 4).2-(weightedAnchors z 3).2)*((weightedCenters z 3).1-(weightedAnchors z 3).1) := by
  rw [← anchor3_binding z, ← center4_binding z, ← center3_binding z]
  simp only [u2796, u2795, u2794, u2793, u2784, u2783, u2723, u2230, u1177, u1111, sub_eq_add_neg, ]

theorem orientation_343_identity (z : Root.Vector) :
    u2805 z = ((weightedCenters z 20).1-(weightedCenters z 4).1)*((weightedCenters z 3).2-(weightedCenters z 4).2)-((weightedCenters z 20).2-(weightedCenters z 4).2)*((weightedCenters z 3).1-(weightedCenters z 4).1) := by
  rw [← center4_binding z, ← center20_binding z, ← center3_binding z]
  simp only [u2805, u2804, u2803, u2802, u2801, u2800, u2799, u2798, u2797, u613, sub_eq_add_neg, ]

theorem orientation_344_identity (z : Root.Vector) :
    u2810 z = ((weightedCenters z 21).1-(weightedCenters z 4).1)*((weightedCenters z 20).2-(weightedCenters z 4).2)-((weightedCenters z 21).2-(weightedCenters z 4).2)*((weightedCenters z 20).1-(weightedCenters z 4).1) := by
  rw [← center4_binding z, ← center21_binding z, ← center20_binding z]
  simp only [u2810, u2809, u2808, u2807, u2806, u2799, u2798, u2797, u617, u613, sub_eq_add_neg, ]

theorem orientation_345_identity (z : Root.Vector) :
    u2814 z = ((weightedCenters z 21).1-(weightedCenters z 4).1)*((weightedCenters z 3).2-(weightedCenters z 4).2)-((weightedCenters z 21).2-(weightedCenters z 4).2)*((weightedCenters z 3).1-(weightedCenters z 4).1) := by
  rw [← center4_binding z, ← center21_binding z, ← center3_binding z]
  simp only [u2814, u2813, u2812, u2811, u2806, u2801, u2800, u2798, u617, u613, sub_eq_add_neg, ]

theorem orientation_346_identity (z : Root.Vector) :
    u2820 z = ((weightedCenters z 20).1-(weightedCenters z 21).1)*((weightedCenters z 3).2-(weightedCenters z 21).2)-((weightedCenters z 20).2-(weightedCenters z 21).2)*((weightedCenters z 3).1-(weightedCenters z 21).1) := by
  rw [← center21_binding z, ← center20_binding z, ← center3_binding z]
  simp only [u2820, u2819, u2818, u2817, u2816, u2815, u1784, u1782, u1741, u1304, sub_eq_add_neg, ]

theorem orientation_347_identity (z : Root.Vector) :
    u2827 z = ((weightedAnchors z 1).1-(weightedCenters z 19).1)*((weightedAnchors z 2).2-(weightedCenters z 19).2)-((weightedAnchors z 1).2-(weightedCenters z 19).2)*((weightedAnchors z 2).1-(weightedCenters z 19).1) := by
  rw [← center19_binding z, ← anchor1_binding z, ← anchor2_binding z]
  simp only [u2827, u2826, u2825, u2824, u2823, u2822, u2821, u1884, u1882, u1880, sub_eq_add_neg, ]

theorem orientation_348_identity (z : Root.Vector) :
    u2833 z = ((weightedAnchors z 1).1-(weightedCenters z 19).1)*((weightedCenters z 2).2-(weightedCenters z 19).2)-((weightedAnchors z 1).2-(weightedCenters z 19).2)*((weightedCenters z 2).1-(weightedCenters z 19).1) := by
  rw [← center19_binding z, ← anchor1_binding z, ← center2_binding z]
  simp only [u2833, u2832, u2831, u2830, u2829, u2828, u2821, u1884, u1882, u1880, sub_eq_add_neg, ]

theorem orientation_349_identity (z : Root.Vector) :
    u2838 z = ((weightedAnchors z 2).1-(weightedAnchors z 1).1)*((weightedCenters z 2).2-(weightedAnchors z 1).2)-((weightedAnchors z 2).2-(weightedAnchors z 1).2)*((weightedCenters z 2).1-(weightedAnchors z 1).1) := by
  rw [← anchor1_binding z, ← anchor2_binding z, ← center2_binding z]
  simp only [u2838, u2837, u2836, u2835, u2834, u2135, u1760, u1759, u1253, u1151, sub_eq_add_neg, ]

theorem orientation_350_identity (z : Root.Vector) :
    u2843 z = ((weightedCenters z 19).1-(weightedAnchors z 2).1)*((weightedCenters z 2).2-(weightedAnchors z 2).2)-((weightedCenters z 19).2-(weightedAnchors z 2).2)*((weightedCenters z 2).1-(weightedAnchors z 2).1) := by
  rw [← anchor2_binding z, ← center19_binding z, ← center2_binding z]
  simp only [u2843, u2842, u2841, u2840, u2839, u2129, u1861, u1860, u1161, u1131, sub_eq_add_neg, ]

theorem orientation_351_identity (z : Root.Vector) :
    u2847 z = ((weightedCenters z 20).1-(weightedAnchors z 2).1)*((weightedCenters z 2).2-(weightedAnchors z 2).2)-((weightedCenters z 20).2-(weightedAnchors z 2).2)*((weightedCenters z 2).1-(weightedAnchors z 2).1) := by
  rw [← anchor2_binding z, ← center20_binding z, ← center2_binding z]
  simp only [u2847, u2846, u2845, u2844, u2839, u2129, u1770, u1769, u1161, u1131, sub_eq_add_neg, ]

theorem orientation_352_identity (z : Root.Vector) :
    u2852 z = ((weightedCenters z 19).1-(weightedCenters z 20).1)*((weightedCenters z 2).2-(weightedCenters z 20).2)-((weightedCenters z 19).2-(weightedCenters z 20).2)*((weightedCenters z 2).1-(weightedCenters z 20).1) := by
  rw [← center20_binding z, ← center19_binding z, ← center2_binding z]
  simp only [u2852, u2851, u2850, u2849, u2848, u2150, u1816, u1815, u1807, u1805, sub_eq_add_neg, ]

theorem orientation_353_identity (z : Root.Vector) :
    u2856 z = ((weightedCenters z 3).1-(weightedAnchors z 2).1)*((weightedCenters z 20).2-(weightedAnchors z 2).2)-((weightedCenters z 3).2-(weightedAnchors z 2).2)*((weightedCenters z 20).1-(weightedAnchors z 2).1) := by
  rw [← anchor2_binding z, ← center3_binding z, ← center20_binding z]
  simp only [u2856, u2855, u2854, u2853, u2778, u2777, u1770, u1769, u1161, u1131, sub_eq_add_neg, ]

theorem orientation_354_identity (z : Root.Vector) :
    u2860 z = ((weightedCenters z 3).1-(weightedAnchors z 2).1)*((weightedCenters z 2).2-(weightedAnchors z 2).2)-((weightedCenters z 3).2-(weightedAnchors z 2).2)*((weightedCenters z 2).1-(weightedAnchors z 2).1) := by
  rw [← anchor2_binding z, ← center3_binding z, ← center2_binding z]
  simp only [u2860, u2859, u2858, u2857, u2839, u2778, u2777, u2129, u1161, u1131, sub_eq_add_neg, ]

theorem orientation_355_identity (z : Root.Vector) :
    u2868 z = ((weightedCenters z 20).1-(weightedCenters z 3).1)*((weightedCenters z 2).2-(weightedCenters z 3).2)-((weightedCenters z 20).2-(weightedCenters z 3).2)*((weightedCenters z 2).1-(weightedCenters z 3).1) := by
  rw [← center3_binding z, ← center20_binding z, ← center2_binding z]
  simp only [u2868, u2867, u2866, u2865, u2864, u2863, u2862, u2861, u404, u402, sub_eq_add_neg, ]

theorem orientation_356_identity (z : Root.Vector) :
    u2872 z = ((weightedCenters z 18).1-(weightedCenters z 19).1)*((weightedAnchors z 1).2-(weightedCenters z 19).2)-((weightedCenters z 18).2-(weightedCenters z 19).2)*((weightedAnchors z 1).1-(weightedCenters z 19).1) := by
  rw [← center19_binding z, ← center18_binding z, ← anchor1_binding z]
  simp only [u2872, u2871, u2870, u2869, u2821, u1891, u1890, u1884, u1882, u1880, sub_eq_add_neg, ]

theorem orientation_357_identity (z : Root.Vector) :
    u2876 z = ((weightedCenters z 18).1-(weightedCenters z 19).1)*((weightedCenters z 2).2-(weightedCenters z 19).2)-((weightedCenters z 18).2-(weightedCenters z 19).2)*((weightedCenters z 2).1-(weightedCenters z 19).1) := by
  rw [← center19_binding z, ← center18_binding z, ← center2_binding z]
  simp only [u2876, u2875, u2874, u2873, u2829, u2828, u1891, u1890, u1882, u1880, sub_eq_add_neg, ]

theorem orientation_358_identity (z : Root.Vector) :
    u2883 z = ((weightedAnchors z 1).1-(weightedCenters z 18).1)*((weightedCenters z 2).2-(weightedCenters z 18).2)-((weightedAnchors z 1).2-(weightedCenters z 18).2)*((weightedCenters z 2).1-(weightedCenters z 18).1) := by
  rw [← center18_binding z, ← anchor1_binding z, ← center2_binding z]
  simp only [u2883, u2882, u2881, u2880, u2879, u2878, u2877, u2150, u2109, u1805, sub_eq_add_neg, ]

theorem orientation_359_identity (z : Root.Vector) :
    u2888 z = ((weightedAnchors z 0).1-(weightedCenters z 18).1)*((weightedAnchors z 1).2-(weightedCenters z 18).2)-((weightedAnchors z 0).2-(weightedCenters z 18).2)*((weightedAnchors z 1).1-(weightedCenters z 18).1) := by
  rw [← center18_binding z, ← anchor0_binding z, ← anchor1_binding z]
  simp only [u2888, u2887, u2886, u2885, u2884, u2878, u2877, u2109, u1809, u1805, sub_eq_add_neg, ]

theorem orientation_360_identity (z : Root.Vector) :
    u2892 z = ((weightedAnchors z 0).1-(weightedCenters z 18).1)*((weightedCenters z 2).2-(weightedCenters z 18).2)-((weightedAnchors z 0).2-(weightedCenters z 18).2)*((weightedCenters z 2).1-(weightedCenters z 18).1) := by
  rw [← center18_binding z, ← anchor0_binding z, ← center2_binding z]
  simp only [u2892, u2891, u2890, u2889, u2884, u2879, u2150, u2109, u1809, u1805, sub_eq_add_neg, ]

theorem orientation_361_identity (z : Root.Vector) :
    u2898 z = ((weightedAnchors z 1).1-(weightedAnchors z 0).1)*((weightedCenters z 2).2-(weightedAnchors z 0).2)-((weightedAnchors z 1).2-(weightedAnchors z 0).2)*((weightedCenters z 2).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor1_binding z, ← center2_binding z]
  simp only [u2898, u2897, u2896, u2895, u2894, u2893, u1244, u1243, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_362_identity (z : Root.Vector) :
    u2905 z = ((weightedCenters z 18).1-(weightedCenters z 2).1)*((weightedAnchors z 0).2-(weightedCenters z 2).2)-((weightedCenters z 18).2-(weightedCenters z 2).2)*((weightedAnchors z 0).1-(weightedCenters z 2).1) := by
  rw [← center2_binding z, ← center18_binding z, ← anchor0_binding z]
  simp only [u2905, u2904, u2903, u2902, u2901, u2900, u2899, u372, u370, u368, sub_eq_add_neg, ]

theorem orientation_363_identity (z : Root.Vector) :
    u2911 z = ((weightedCenters z 18).1-(weightedCenters z 2).1)*((weightedCenters z 1).2-(weightedCenters z 2).2)-((weightedCenters z 18).2-(weightedCenters z 2).2)*((weightedCenters z 1).1-(weightedCenters z 2).1) := by
  rw [← center2_binding z, ← center18_binding z, ← center1_binding z]
  simp only [u2911, u2910, u2909, u2908, u2907, u2906, u2899, u372, u370, u368, sub_eq_add_neg, ]

theorem orientation_364_identity (z : Root.Vector) :
    u2917 z = ((weightedAnchors z 0).1-(weightedCenters z 18).1)*((weightedCenters z 1).2-(weightedCenters z 18).2)-((weightedAnchors z 0).2-(weightedCenters z 18).2)*((weightedCenters z 1).1-(weightedCenters z 18).1) := by
  rw [← center18_binding z, ← anchor0_binding z, ← center1_binding z]
  simp only [u2917, u2916, u2915, u2914, u2913, u2912, u2884, u2109, u1809, u1805, sub_eq_add_neg, ]

theorem orientation_365_identity (z : Root.Vector) :
    u2923 z = ((weightedCenters z 2).1-(weightedAnchors z 0).1)*((weightedCenters z 1).2-(weightedAnchors z 0).2)-((weightedCenters z 2).2-(weightedAnchors z 0).2)*((weightedCenters z 1).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← center2_binding z, ← center1_binding z]
  simp only [u2923, u2922, u2921, u2920, u2919, u2918, u2894, u2893, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_366_identity (z : Root.Vector) :
    u2927 z = ((weightedAnchors z 1).1-(weightedAnchors z 0).1)*((weightedCenters z 1).2-(weightedAnchors z 0).2)-((weightedAnchors z 1).2-(weightedAnchors z 0).2)*((weightedCenters z 1).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor1_binding z, ← center1_binding z]
  simp only [u2927, u2926, u2925, u2924, u2919, u2918, u1244, u1243, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_367_identity (z : Root.Vector) :
    u2933 z = ((weightedCenters z 2).1-(weightedAnchors z 1).1)*((weightedCenters z 1).2-(weightedAnchors z 1).2)-((weightedCenters z 2).2-(weightedAnchors z 1).2)*((weightedCenters z 1).1-(weightedAnchors z 1).1) := by
  rw [← anchor1_binding z, ← center2_binding z, ← center1_binding z]
  simp only [u2933, u2932, u2931, u2930, u2929, u2928, u2834, u2135, u1253, u1151, sub_eq_add_neg, ]

theorem orientation_368_identity (z : Root.Vector) :
    u2939 z = ((weightedCenters z 19).1-(weightedCenters z 2).1)*((weightedCenters z 18).2-(weightedCenters z 2).2)-((weightedCenters z 19).2-(weightedCenters z 2).2)*((weightedCenters z 18).1-(weightedCenters z 2).1) := by
  rw [← center2_binding z, ← center19_binding z, ← center18_binding z]
  simp only [u2939, u2938, u2937, u2936, u2935, u2934, u2899, u372, u370, u368, sub_eq_add_neg, ]

theorem orientation_369_identity (z : Root.Vector) :
    u2943 z = ((weightedCenters z 19).1-(weightedCenters z 2).1)*((weightedCenters z 1).2-(weightedCenters z 2).2)-((weightedCenters z 19).2-(weightedCenters z 2).2)*((weightedCenters z 1).1-(weightedCenters z 2).1) := by
  rw [← center2_binding z, ← center19_binding z, ← center1_binding z]
  simp only [u2943, u2942, u2941, u2940, u2935, u2934, u2907, u2906, u370, u368, sub_eq_add_neg, ]

theorem orientation_370_identity (z : Root.Vector) :
    u2949 z = ((weightedCenters z 18).1-(weightedCenters z 19).1)*((weightedCenters z 1).2-(weightedCenters z 19).2)-((weightedCenters z 18).2-(weightedCenters z 19).2)*((weightedCenters z 1).1-(weightedCenters z 19).1) := by
  rw [← center19_binding z, ← center18_binding z, ← center1_binding z]
  simp only [u2949, u2948, u2947, u2946, u2945, u2944, u1891, u1890, u1882, u1880, sub_eq_add_neg, ]

theorem orientation_371_identity (z : Root.Vector) :
    u2953 z = ((weightedCenters z 20).1-(weightedCenters z 2).1)*((weightedCenters z 19).2-(weightedCenters z 2).2)-((weightedCenters z 20).2-(weightedCenters z 2).2)*((weightedCenters z 19).1-(weightedCenters z 2).1) := by
  rw [← center2_binding z, ← center20_binding z, ← center19_binding z]
  simp only [u2953, u2952, u2951, u2950, u2935, u2934, u373, u372, u370, u368, sub_eq_add_neg, ]

theorem orientation_372_identity (z : Root.Vector) :
    u2956 z = ((weightedCenters z 20).1-(weightedCenters z 2).1)*((weightedCenters z 1).2-(weightedCenters z 2).2)-((weightedCenters z 20).2-(weightedCenters z 2).2)*((weightedCenters z 1).1-(weightedCenters z 2).1) := by
  rw [← center2_binding z, ← center20_binding z, ← center1_binding z]
  simp only [u2956, u2955, u2954, u2908, u2907, u2906, u373, u372, u370, u368, sub_eq_add_neg, ]

theorem orientation_373_identity (z : Root.Vector) :
    u2961 z = ((weightedCenters z 19).1-(weightedCenters z 20).1)*((weightedCenters z 1).2-(weightedCenters z 20).2)-((weightedCenters z 19).2-(weightedCenters z 20).2)*((weightedCenters z 1).1-(weightedCenters z 20).1) := by
  rw [← center20_binding z, ← center19_binding z, ← center1_binding z]
  simp only [u2961, u2960, u2959, u2958, u2957, u2912, u1816, u1815, u1807, u1805, sub_eq_add_neg, ]

theorem orientation_374_identity (z : Root.Vector) :
    u2966 z = ((weightedAnchors z 14).1-(weightedCenters z 18).1)*((weightedAnchors z 0).2-(weightedCenters z 18).2)-((weightedAnchors z 14).2-(weightedCenters z 18).2)*((weightedAnchors z 0).1-(weightedCenters z 18).1) := by
  rw [← center18_binding z, ← anchor14_binding z, ← anchor0_binding z]
  simp only [u2966, u2965, u2964, u2963, u2962, u2884, u2877, u2109, u1809, u1805, sub_eq_add_neg, ]

theorem orientation_375_identity (z : Root.Vector) :
    u2971 z = ((weightedAnchors z 14).1-(weightedCenters z 18).1)*((weightedCenters z 0).2-(weightedCenters z 18).2)-((weightedAnchors z 14).2-(weightedCenters z 18).2)*((weightedCenters z 0).1-(weightedCenters z 18).1) := by
  rw [← center18_binding z, ← anchor14_binding z, ← center0_binding z]
  simp only [u2971, u2970, u2969, u2968, u2967, u2962, u2912, u2877, u2109, u1805, sub_eq_add_neg, ]

theorem orientation_376_identity (z : Root.Vector) :
    u2976 z = ((weightedAnchors z 0).1-(weightedAnchors z 14).1)*((weightedCenters z 0).2-(weightedAnchors z 14).2)-((weightedAnchors z 0).2-(weightedAnchors z 14).2)*((weightedCenters z 0).1-(weightedAnchors z 14).1) := by
  rw [← anchor14_binding z, ← anchor0_binding z, ← center0_binding z]
  simp only [u2976, u2975, u2974, u2973, u2972, u2928, u1154, u1153, u1152, u1151, sub_eq_add_neg, ]

theorem orientation_377_identity (z : Root.Vector) :
    u2981 z = ((weightedCenters z 18).1-(weightedAnchors z 0).1)*((weightedCenters z 0).2-(weightedAnchors z 0).2)-((weightedCenters z 18).2-(weightedAnchors z 0).2)*((weightedCenters z 0).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← center18_binding z, ← center0_binding z]
  simp only [u2981, u2980, u2979, u2978, u2977, u2918, u1910, u1799, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_378_identity (z : Root.Vector) :
    u2985 z = ((weightedCenters z 1).1-(weightedAnchors z 0).1)*((weightedCenters z 18).2-(weightedAnchors z 0).2)-((weightedCenters z 1).2-(weightedAnchors z 0).2)*((weightedCenters z 18).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← center1_binding z, ← center18_binding z]
  simp only [u2985, u2984, u2983, u2982, u2919, u2918, u1910, u1799, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_379_identity (z : Root.Vector) :
    u2989 z = ((weightedCenters z 1).1-(weightedAnchors z 0).1)*((weightedCenters z 0).2-(weightedAnchors z 0).2)-((weightedCenters z 1).2-(weightedAnchors z 0).2)*((weightedCenters z 0).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← center1_binding z, ← center0_binding z]
  simp only [u2989, u2988, u2987, u2986, u2977, u2919, u2918, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_380_identity (z : Root.Vector) :
    u2997 z = ((weightedCenters z 18).1-(weightedCenters z 1).1)*((weightedCenters z 0).2-(weightedCenters z 1).2)-((weightedCenters z 18).2-(weightedCenters z 1).2)*((weightedCenters z 0).1-(weightedCenters z 1).1) := by
  rw [← center1_binding z, ← center18_binding z, ← center0_binding z]
  simp only [u2997, u2996, u2995, u2994, u2993, u2992, u2991, u2990, u314, u313, sub_eq_add_neg, ]

theorem orientation_381_identity (z : Root.Vector) :
    u3001 z = ((weightedCenters z 14).1-(weightedCenters z 18).1)*((weightedAnchors z 14).2-(weightedCenters z 18).2)-((weightedCenters z 14).2-(weightedCenters z 18).2)*((weightedAnchors z 14).1-(weightedCenters z 18).1) := by
  rw [← center18_binding z, ← center14_binding z, ← anchor14_binding z]
  simp only [u3001, u3000, u2999, u2998, u2962, u2877, u2151, u2150, u2109, u1805, sub_eq_add_neg, ]

theorem orientation_382_identity (z : Root.Vector) :
    u3005 z = ((weightedCenters z 14).1-(weightedCenters z 18).1)*((weightedCenters z 0).2-(weightedCenters z 18).2)-((weightedCenters z 14).2-(weightedCenters z 18).2)*((weightedCenters z 0).1-(weightedCenters z 18).1) := by
  rw [← center18_binding z, ← center14_binding z, ← center0_binding z]
  simp only [u3005, u3004, u3003, u3002, u2967, u2912, u2151, u2150, u2109, u1805, sub_eq_add_neg, ]

theorem orientation_383_identity (z : Root.Vector) :
    u3012 z = ((weightedAnchors z 14).1-(weightedCenters z 14).1)*((weightedCenters z 0).2-(weightedCenters z 14).2)-((weightedAnchors z 14).2-(weightedCenters z 14).2)*((weightedCenters z 0).1-(weightedCenters z 14).1) := by
  rw [← center14_binding z, ← anchor14_binding z, ← center0_binding z]
  simp only [u3012, u3011, u3010, u3009, u3008, u3007, u3006, u2906, u2188, u368, sub_eq_add_neg, ]

theorem orientation_384_identity (z : Root.Vector) :
    u3017 z = ((weightedCenters z 19).1-(weightedCenters z 1).1)*((weightedCenters z 18).2-(weightedCenters z 1).2)-((weightedCenters z 19).2-(weightedCenters z 1).2)*((weightedCenters z 18).1-(weightedCenters z 1).1) := by
  rw [← center1_binding z, ← center19_binding z, ← center18_binding z]
  simp only [u3017, u3016, u3015, u3014, u3013, u2992, u2991, u2990, u317, u313, sub_eq_add_neg, ]

theorem orientation_385_identity (z : Root.Vector) :
    u3021 z = ((weightedCenters z 19).1-(weightedCenters z 1).1)*((weightedCenters z 0).2-(weightedCenters z 1).2)-((weightedCenters z 19).2-(weightedCenters z 1).2)*((weightedCenters z 0).1-(weightedCenters z 1).1) := by
  rw [← center1_binding z, ← center19_binding z, ← center0_binding z]
  simp only [u3021, u3020, u3019, u3018, u3013, u2993, u2991, u317, u314, u313, sub_eq_add_neg, ]

theorem orientation_386_identity (z : Root.Vector) :
    u3024 z = ((weightedCenters z 18).1-(weightedCenters z 19).1)*((weightedCenters z 0).2-(weightedCenters z 19).2)-((weightedCenters z 18).2-(weightedCenters z 19).2)*((weightedCenters z 0).1-(weightedCenters z 19).1) := by
  rw [← center19_binding z, ← center18_binding z, ← center0_binding z]
  simp only [u3024, u3023, u3022, u2948, u2947, u2944, u1891, u1890, u1882, u1880, sub_eq_add_neg, ]

theorem orientation_387_identity (z : Root.Vector) :
    u3030 z = ((weightedAnchors z 1).1-(weightedAnchors z 0).1)*((weightedAnchors z 2).2-(weightedAnchors z 0).2)-((weightedAnchors z 1).2-(weightedAnchors z 0).2)*((weightedAnchors z 2).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor1_binding z, ← anchor2_binding z]
  simp only [u3030, u3029, u3028, u3027, u3026, u3025, u1244, u1243, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_388_identity (z : Root.Vector) :
    u3034 z = ((weightedAnchors z 2).1-(weightedAnchors z 0).1)*((weightedAnchors z 3).2-(weightedAnchors z 0).2)-((weightedAnchors z 2).2-(weightedAnchors z 0).2)*((weightedAnchors z 3).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor2_binding z, ← anchor3_binding z]
  simp only [u3034, u3033, u3032, u3031, u3026, u3025, u1236, u1235, u1234, u1233, sub_eq_add_neg, ]

theorem orientation_389_identity (z : Root.Vector) :
    u3040 z = ((weightedAnchors z 3).1-(weightedAnchors z 0).1)*((weightedAnchors z 4).2-(weightedAnchors z 0).2)-((weightedAnchors z 3).2-(weightedAnchors z 0).2)*((weightedAnchors z 4).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor3_binding z, ← anchor4_binding z]
  simp only [u3040, u3039, u3038, u3037, u3036, u3035, u1236, u1235, u1234, u1233, sub_eq_add_neg, ]

theorem orientation_390_identity (z : Root.Vector) :
    u3046 z = ((weightedAnchors z 4).1-(weightedAnchors z 0).1)*((weightedAnchors z 5).2-(weightedAnchors z 0).2)-((weightedAnchors z 4).2-(weightedAnchors z 0).2)*((weightedAnchors z 5).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor4_binding z, ← anchor5_binding z]
  simp only [u3046, u3045, u3044, u3043, u3042, u3041, u3036, u3035, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_391_identity (z : Root.Vector) :
    u3052 z = ((weightedAnchors z 5).1-(weightedAnchors z 0).1)*((weightedAnchors z 6).2-(weightedAnchors z 0).2)-((weightedAnchors z 5).2-(weightedAnchors z 0).2)*((weightedAnchors z 6).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor5_binding z, ← anchor6_binding z]
  simp only [u3052, u3051, u3050, u3049, u3048, u3047, u3042, u3041, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_392_identity (z : Root.Vector) :
    u3058 z = ((weightedAnchors z 6).1-(weightedAnchors z 0).1)*((weightedAnchors z 7).2-(weightedAnchors z 0).2)-((weightedAnchors z 6).2-(weightedAnchors z 0).2)*((weightedAnchors z 7).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor6_binding z, ← anchor7_binding z]
  simp only [u3058, u3057, u3056, u3055, u3054, u3053, u3048, u3047, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_393_identity (z : Root.Vector) :
    u3063 z = ((weightedAnchors z 7).1-(weightedAnchors z 0).1)*((weightedAnchors z 8).2-(weightedAnchors z 0).2)-((weightedAnchors z 7).2-(weightedAnchors z 0).2)*((weightedAnchors z 8).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor7_binding z, ← anchor8_binding z]
  simp only [u3063, u3062, u3061, u3060, u3059, u3054, u3053, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_394_identity (z : Root.Vector) :
    u3068 z = ((weightedAnchors z 8).1-(weightedAnchors z 0).1)*((weightedAnchors z 9).2-(weightedAnchors z 0).2)-((weightedAnchors z 8).2-(weightedAnchors z 0).2)*((weightedAnchors z 9).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor8_binding z, ← anchor9_binding z]
  simp only [u3068, u3067, u3066, u3065, u3064, u3059, u3053, u3047, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_395_identity (z : Root.Vector) :
    u3074 z = ((weightedAnchors z 9).1-(weightedAnchors z 0).1)*((weightedAnchors z 10).2-(weightedAnchors z 0).2)-((weightedAnchors z 9).2-(weightedAnchors z 0).2)*((weightedAnchors z 10).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor9_binding z, ← anchor10_binding z]
  simp only [u3074, u3073, u3072, u3071, u3070, u3069, u3064, u3047, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_396_identity (z : Root.Vector) :
    u3079 z = ((weightedAnchors z 10).1-(weightedAnchors z 0).1)*((weightedAnchors z 11).2-(weightedAnchors z 0).2)-((weightedAnchors z 10).2-(weightedAnchors z 0).2)*((weightedAnchors z 11).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor10_binding z, ← anchor11_binding z]
  simp only [u3079, u3078, u3077, u3076, u3075, u3070, u3069, u3035, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_397_identity (z : Root.Vector) :
    u3084 z = ((weightedAnchors z 11).1-(weightedAnchors z 0).1)*((weightedAnchors z 12).2-(weightedAnchors z 0).2)-((weightedAnchors z 11).2-(weightedAnchors z 0).2)*((weightedAnchors z 12).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor11_binding z, ← anchor12_binding z]
  simp only [u3084, u3083, u3082, u3081, u3080, u3075, u3035, u1235, u1234, u1233, sub_eq_add_neg, ]

theorem orientation_398_identity (z : Root.Vector) :
    u3089 z = ((weightedAnchors z 12).1-(weightedAnchors z 0).1)*((weightedAnchors z 13).2-(weightedAnchors z 0).2)-((weightedAnchors z 12).2-(weightedAnchors z 0).2)*((weightedAnchors z 13).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor12_binding z, ← anchor13_binding z]
  simp only [u3089, u3088, u3087, u3086, u3085, u3080, u3025, u1235, u1234, u1233, sub_eq_add_neg, ]

theorem orientation_399_identity (z : Root.Vector) :
    u3094 z = ((weightedAnchors z 13).1-(weightedAnchors z 0).1)*((weightedAnchors z 14).2-(weightedAnchors z 0).2)-((weightedAnchors z 13).2-(weightedAnchors z 0).2)*((weightedAnchors z 14).1-(weightedAnchors z 0).1) := by
  rw [← anchor0_binding z, ← anchor13_binding z, ← anchor14_binding z]
  simp only [u3094, u3093, u3092, u3091, u3090, u3085, u3025, u1243, u1235, u1233, sub_eq_add_neg, ]

theorem orientation_400_identity (z : Root.Vector) :
    u322 z = ((weightedCenters z 1).1-(weightedCenters z 0).1)*((weightedCenters z 19).2-(weightedCenters z 0).2)-((weightedCenters z 1).2-(weightedCenters z 0).2)*((weightedCenters z 19).1-(weightedCenters z 0).1) := by
  rw [← center0_binding z, ← center1_binding z, ← center19_binding z]
  simp only [u322, u321, u320, u319, u318, u317, u316, u315, u314, u313, sub_eq_add_neg, ]

theorem orientation_401_identity (z : Root.Vector) :
    u3101 z = ((weightedCenters z 18).1-(weightedCenters z 0).1)*((weightedCenters z 14).2-(weightedCenters z 0).2)-((weightedCenters z 18).2-(weightedCenters z 0).2)*((weightedCenters z 14).1-(weightedCenters z 0).1) := by
  rw [← center0_binding z, ← center18_binding z, ← center14_binding z]
  simp only [u3101, u3100, u3099, u3098, u3097, u3096, u3095, u2990, u315, u313, sub_eq_add_neg, ]

theorem orientation_402_identity (z : Root.Vector) :
    u3105 z = ((weightedCenters z 19).1-(weightedCenters z 0).1)*((weightedCenters z 18).2-(weightedCenters z 0).2)-((weightedCenters z 19).2-(weightedCenters z 0).2)*((weightedCenters z 18).1-(weightedCenters z 0).1) := by
  rw [← center0_binding z, ← center19_binding z, ← center18_binding z]
  simp only [u3105, u3104, u3103, u3102, u3095, u2990, u318, u317, u315, u313, sub_eq_add_neg, ]

theorem orientation_403_identity (z : Root.Vector) :
    u3111 z = ((weightedCenters z 2).1-(weightedCenters z 1).1)*((weightedCenters z 20).2-(weightedCenters z 1).2)-((weightedCenters z 2).2-(weightedCenters z 1).2)*((weightedCenters z 20).1-(weightedCenters z 1).1) := by
  rw [← center1_binding z, ← center2_binding z, ← center20_binding z]
  simp only [u3111, u3110, u3109, u3108, u3107, u3106, u3096, u2991, u2990, u313, sub_eq_add_neg, ]

theorem orientation_404_identity (z : Root.Vector) :
    u3115 z = ((weightedCenters z 20).1-(weightedCenters z 1).1)*((weightedCenters z 19).2-(weightedCenters z 1).2)-((weightedCenters z 20).2-(weightedCenters z 1).2)*((weightedCenters z 19).1-(weightedCenters z 1).1) := by
  rw [← center1_binding z, ← center20_binding z, ← center19_binding z]
  simp only [u3115, u3114, u3113, u3112, u3107, u3013, u2991, u2990, u317, u313, sub_eq_add_neg, ]

theorem orientation_405_identity (z : Root.Vector) :
    u377 z = ((weightedCenters z 3).1-(weightedCenters z 2).1)*((weightedCenters z 20).2-(weightedCenters z 2).2)-((weightedCenters z 3).2-(weightedCenters z 2).2)*((weightedCenters z 20).1-(weightedCenters z 2).1) := by
  rw [← center2_binding z, ← center3_binding z, ← center20_binding z]
  simp only [u377, u376, u375, u374, u373, u372, u371, u370, u369, u368, sub_eq_add_neg, ]

theorem orientation_406_identity (z : Root.Vector) :
    u411 z = ((weightedCenters z 4).1-(weightedCenters z 3).1)*((weightedCenters z 21).2-(weightedCenters z 3).2)-((weightedCenters z 4).2-(weightedCenters z 3).2)*((weightedCenters z 21).1-(weightedCenters z 3).1) := by
  rw [← center3_binding z, ← center4_binding z, ← center21_binding z]
  simp only [u411, u410, u409, u408, u407, u406, u405, u404, u403, u402, sub_eq_add_neg, ]

theorem orientation_407_identity (z : Root.Vector) :
    u3119 z = ((weightedCenters z 21).1-(weightedCenters z 3).1)*((weightedCenters z 20).2-(weightedCenters z 3).2)-((weightedCenters z 21).2-(weightedCenters z 3).2)*((weightedCenters z 20).1-(weightedCenters z 3).1) := by
  rw [← center3_binding z, ← center21_binding z, ← center20_binding z]
  simp only [u3119, u3118, u3117, u3116, u2862, u2861, u407, u406, u404, u402, sub_eq_add_neg, ]

theorem orientation_408_identity (z : Root.Vector) :
    u3124 z = ((weightedCenters z 5).1-(weightedCenters z 4).1)*((weightedCenters z 21).2-(weightedCenters z 4).2)-((weightedCenters z 5).2-(weightedCenters z 4).2)*((weightedCenters z 21).1-(weightedCenters z 4).1) := by
  rw [← center4_binding z, ← center5_binding z, ← center21_binding z]
  simp only [u3124, u3123, u3122, u3121, u3120, u2806, u2798, u2301, u617, u613, sub_eq_add_neg, ]

theorem orientation_409_identity (z : Root.Vector) :
    u459 z = ((weightedCenters z 6).1-(weightedCenters z 5).1)*((weightedCenters z 22).2-(weightedCenters z 5).2)-((weightedCenters z 6).2-(weightedCenters z 5).2)*((weightedCenters z 22).1-(weightedCenters z 5).1) := by
  rw [← center5_binding z, ← center6_binding z, ← center22_binding z]
  simp only [u459, u458, u457, u456, u455, u454, u453, u452, u451, u450, sub_eq_add_neg, ]

theorem orientation_410_identity (z : Root.Vector) :
    u3128 z = ((weightedCenters z 22).1-(weightedCenters z 5).1)*((weightedCenters z 21).2-(weightedCenters z 5).2)-((weightedCenters z 22).2-(weightedCenters z 5).2)*((weightedCenters z 21).1-(weightedCenters z 5).1) := by
  rw [← center5_binding z, ← center22_binding z, ← center21_binding z]
  simp only [u3128, u3127, u3126, u3125, u2742, u2741, u455, u454, u452, u450, sub_eq_add_neg, ]

theorem orientation_411_identity (z : Root.Vector) :
    u3134 z = ((weightedCenters z 7).1-(weightedCenters z 6).1)*((weightedCenters z 23).2-(weightedCenters z 6).2)-((weightedCenters z 7).2-(weightedCenters z 6).2)*((weightedCenters z 23).1-(weightedCenters z 6).1) := by
  rw [← center6_binding z, ← center7_binding z, ← center23_binding z]
  simp only [u3134, u3133, u3132, u3131, u3130, u3129, u2690, u2449, u2447, u576, sub_eq_add_neg, ]

theorem orientation_412_identity (z : Root.Vector) :
    u3138 z = ((weightedCenters z 23).1-(weightedCenters z 6).1)*((weightedCenters z 22).2-(weightedCenters z 6).2)-((weightedCenters z 23).2-(weightedCenters z 6).2)*((weightedCenters z 22).1-(weightedCenters z 6).1) := by
  rw [← center6_binding z, ← center23_binding z, ← center22_binding z]
  simp only [u3138, u3137, u3136, u3135, u3130, u2698, u2697, u2690, u2447, u576, sub_eq_add_neg, ]

theorem orientation_413_identity (z : Root.Vector) :
    u509 z = ((weightedCenters z 8).1-(weightedCenters z 7).1)*((weightedCenters z 23).2-(weightedCenters z 7).2)-((weightedCenters z 8).2-(weightedCenters z 7).2)*((weightedCenters z 23).1-(weightedCenters z 7).1) := by
  rw [← center7_binding z, ← center8_binding z, ← center23_binding z]
  simp only [u509, u508, u507, u506, u505, u504, u503, u502, u501, u500, sub_eq_add_neg, ]

theorem orientation_414_identity (z : Root.Vector) :
    u543 z = ((weightedCenters z 9).1-(weightedCenters z 8).1)*((weightedCenters z 24).2-(weightedCenters z 8).2)-((weightedCenters z 9).2-(weightedCenters z 8).2)*((weightedCenters z 24).1-(weightedCenters z 8).1) := by
  rw [← center8_binding z, ← center9_binding z, ← center24_binding z]
  simp only [u543, u542, u541, u540, u539, u538, u537, u536, u535, u534, sub_eq_add_neg, ]

theorem orientation_415_identity (z : Root.Vector) :
    u3142 z = ((weightedCenters z 24).1-(weightedCenters z 8).1)*((weightedCenters z 23).2-(weightedCenters z 8).2)-((weightedCenters z 24).2-(weightedCenters z 8).2)*((weightedCenters z 23).1-(weightedCenters z 8).1) := by
  rw [← center8_binding z, ← center24_binding z, ← center23_binding z]
  simp only [u3142, u3141, u3140, u3139, u2560, u539, u538, u536, u534, sub_eq_add_neg, ]

theorem orientation_416_identity (z : Root.Vector) :
    u3147 z = ((weightedCenters z 10).1-(weightedCenters z 9).1)*((weightedCenters z 24).2-(weightedCenters z 9).2)-((weightedCenters z 10).2-(weightedCenters z 9).2)*((weightedCenters z 24).1-(weightedCenters z 9).1) := by
  rw [← center9_binding z, ← center10_binding z, ← center24_binding z]
  simp only [u3147, u3146, u3145, u3144, u3143, u2604, u2506, u2499, u504, u500, sub_eq_add_neg, ]

theorem orientation_417_identity (z : Root.Vector) :
    u585 z = ((weightedCenters z 11).1-(weightedCenters z 10).1)*((weightedCenters z 25).2-(weightedCenters z 10).2)-((weightedCenters z 11).2-(weightedCenters z 10).2)*((weightedCenters z 25).1-(weightedCenters z 10).1) := by
  rw [← center10_binding z, ← center11_binding z, ← center25_binding z]
  simp only [u585, u584, u583, u582, u581, u580, u579, u578, u577, u576, sub_eq_add_neg, ]

theorem orientation_418_identity (z : Root.Vector) :
    u3151 z = ((weightedCenters z 25).1-(weightedCenters z 10).1)*((weightedCenters z 24).2-(weightedCenters z 10).2)-((weightedCenters z 25).2-(weightedCenters z 10).2)*((weightedCenters z 24).1-(weightedCenters z 10).1) := by
  rw [← center10_binding z, ← center25_binding z, ← center24_binding z]
  simp only [u3151, u3150, u3149, u3148, u2448, u2447, u581, u580, u578, u576, sub_eq_add_neg, ]

theorem orientation_419_identity (z : Root.Vector) :
    u3157 z = ((weightedCenters z 12).1-(weightedCenters z 11).1)*((weightedCenters z 26).2-(weightedCenters z 11).2)-((weightedCenters z 12).2-(weightedCenters z 11).2)*((weightedCenters z 26).1-(weightedCenters z 11).1) := by
  rw [← center11_binding z, ← center12_binding z, ← center26_binding z]
  simp only [u3157, u3156, u3155, u3154, u3153, u3152, u2743, u2741, u2392, u450, sub_eq_add_neg, ]

theorem orientation_420_identity (z : Root.Vector) :
    u3161 z = ((weightedCenters z 26).1-(weightedCenters z 11).1)*((weightedCenters z 25).2-(weightedCenters z 11).2)-((weightedCenters z 26).2-(weightedCenters z 11).2)*((weightedCenters z 25).1-(weightedCenters z 11).1) := by
  rw [← center11_binding z, ← center26_binding z, ← center25_binding z]
  simp only [u3161, u3160, u3159, u3158, u3153, u2741, u2400, u2399, u2392, u450, sub_eq_add_neg, ]

theorem orientation_421_identity (z : Root.Vector) :
    u622 z = ((weightedCenters z 13).1-(weightedCenters z 12).1)*((weightedCenters z 26).2-(weightedCenters z 12).2)-((weightedCenters z 13).2-(weightedCenters z 12).2)*((weightedCenters z 26).1-(weightedCenters z 12).1) := by
  rw [← center12_binding z, ← center13_binding z, ← center26_binding z]
  simp only [u622, u621, u620, u619, u618, u617, u616, u615, u614, u613, sub_eq_add_neg, ]

theorem orientation_422_identity (z : Root.Vector) :
    u656 z = ((weightedCenters z 14).1-(weightedCenters z 13).1)*((weightedCenters z 18).2-(weightedCenters z 13).2)-((weightedCenters z 14).2-(weightedCenters z 13).2)*((weightedCenters z 18).1-(weightedCenters z 13).1) := by
  rw [← center13_binding z, ← center14_binding z, ← center18_binding z]
  simp only [u656, u655, u654, u653, u652, u651, u650, u649, u648, u647, sub_eq_add_neg, ]

theorem orientation_423_identity (z : Root.Vector) :
    u3165 z = ((weightedCenters z 18).1-(weightedCenters z 13).1)*((weightedCenters z 26).2-(weightedCenters z 13).2)-((weightedCenters z 18).2-(weightedCenters z 13).2)*((weightedCenters z 26).1-(weightedCenters z 13).1) := by
  rw [← center13_binding z, ← center18_binding z, ← center26_binding z]
  simp only [u3165, u3164, u3163, u3162, u2255, u2254, u652, u651, u649, u647, sub_eq_add_neg, ]

theorem orientation_424_identity (z : Root.Vector) :
    u693 z = ((weightedCenters z 16).1-(weightedCenters z 15).1)*((weightedCenters z 17).2-(weightedCenters z 15).2)-((weightedCenters z 16).2-(weightedCenters z 15).2)*((weightedCenters z 17).1-(weightedCenters z 15).1) := by
  rw [← center15_binding z, ← center16_binding z, ← center17_binding z]
  simp only [u693, u692, u691, u690, u689, u688, u687, u686, u685, u684, sub_eq_add_neg, ]

theorem orientation_425_identity (z : Root.Vector) :
    u3169 z = ((weightedCenters z 19).1-(weightedCenters z 15).1)*((weightedCenters z 16).2-(weightedCenters z 15).2)-((weightedCenters z 19).2-(weightedCenters z 15).2)*((weightedCenters z 16).1-(weightedCenters z 15).1) := by
  rw [← center15_binding z, ← center19_binding z, ← center16_binding z]
  simp only [u3169, u3168, u3167, u3166, u731, u730, u687, u686, u685, u684, sub_eq_add_neg, ]

theorem orientation_426_identity (z : Root.Vector) :
    u3173 z = ((weightedCenters z 17).1-(weightedCenters z 15).1)*((weightedCenters z 25).2-(weightedCenters z 15).2)-((weightedCenters z 17).2-(weightedCenters z 15).2)*((weightedCenters z 25).1-(weightedCenters z 15).1) := by
  rw [← center15_binding z, ← center17_binding z, ← center25_binding z]
  simp only [u3173, u3172, u3171, u3170, u769, u768, u689, u688, u686, u684, sub_eq_add_neg, ]

theorem orientation_427_identity (z : Root.Vector) :
    u735 z = ((weightedCenters z 18).1-(weightedCenters z 15).1)*((weightedCenters z 19).2-(weightedCenters z 15).2)-((weightedCenters z 18).2-(weightedCenters z 15).2)*((weightedCenters z 19).1-(weightedCenters z 15).1) := by
  rw [← center15_binding z, ← center18_binding z, ← center19_binding z]
  simp only [u735, u734, u733, u732, u731, u730, u729, u728, u686, u684, sub_eq_add_neg, ]

theorem orientation_428_identity (z : Root.Vector) :
    u3177 z = ((weightedCenters z 26).1-(weightedCenters z 15).1)*((weightedCenters z 18).2-(weightedCenters z 15).2)-((weightedCenters z 26).2-(weightedCenters z 15).2)*((weightedCenters z 18).1-(weightedCenters z 15).1) := by
  rw [← center15_binding z, ← center26_binding z, ← center18_binding z]
  simp only [u3177, u3176, u3175, u3174, u771, u770, u729, u728, u686, u684, sub_eq_add_neg, ]

theorem orientation_429_identity (z : Root.Vector) :
    u775 z = ((weightedCenters z 25).1-(weightedCenters z 15).1)*((weightedCenters z 26).2-(weightedCenters z 15).2)-((weightedCenters z 25).2-(weightedCenters z 15).2)*((weightedCenters z 26).1-(weightedCenters z 15).1) := by
  rw [← center15_binding z, ← center25_binding z, ← center26_binding z]
  simp only [u775, u774, u773, u772, u771, u770, u769, u768, u686, u684, sub_eq_add_neg, ]

theorem orientation_430_identity (z : Root.Vector) :
    u3181 z = ((weightedCenters z 22).1-(weightedCenters z 16).1)*((weightedCenters z 17).2-(weightedCenters z 16).2)-((weightedCenters z 22).2-(weightedCenters z 16).2)*((weightedCenters z 17).1-(weightedCenters z 16).1) := by
  rw [← center16_binding z, ← center22_binding z, ← center17_binding z]
  simp only [u3181, u3180, u3179, u3178, u2080, u2079, u849, u848, u806, u804, sub_eq_add_neg, ]

theorem orientation_431_identity (z : Root.Vector) :
    u813 z = ((weightedCenters z 19).1-(weightedCenters z 16).1)*((weightedCenters z 20).2-(weightedCenters z 16).2)-((weightedCenters z 19).2-(weightedCenters z 16).2)*((weightedCenters z 20).1-(weightedCenters z 16).1) := by
  rw [← center16_binding z, ← center19_binding z, ← center20_binding z]
  simp only [u813, u812, u811, u810, u809, u808, u807, u806, u805, u804, sub_eq_add_neg, ]

theorem orientation_432_identity (z : Root.Vector) :
    u3185 z = ((weightedCenters z 20).1-(weightedCenters z 16).1)*((weightedCenters z 21).2-(weightedCenters z 16).2)-((weightedCenters z 20).2-(weightedCenters z 16).2)*((weightedCenters z 21).1-(weightedCenters z 16).1) := by
  rw [← center16_binding z, ← center20_binding z, ← center21_binding z]
  simp only [u3185, u3184, u3183, u3182, u847, u846, u809, u808, u806, u804, sub_eq_add_neg, ]

theorem orientation_433_identity (z : Root.Vector) :
    u853 z = ((weightedCenters z 21).1-(weightedCenters z 16).1)*((weightedCenters z 22).2-(weightedCenters z 16).2)-((weightedCenters z 21).2-(weightedCenters z 16).2)*((weightedCenters z 22).1-(weightedCenters z 16).1) := by
  rw [← center16_binding z, ← center21_binding z, ← center22_binding z]
  simp only [u853, u852, u851, u850, u849, u848, u847, u846, u806, u804, sub_eq_add_neg, ]

theorem orientation_434_identity (z : Root.Vector) :
    u887 z = ((weightedCenters z 22).1-(weightedCenters z 17).1)*((weightedCenters z 23).2-(weightedCenters z 17).2)-((weightedCenters z 22).2-(weightedCenters z 17).2)*((weightedCenters z 23).1-(weightedCenters z 17).1) := by
  rw [← center17_binding z, ← center22_binding z, ← center23_binding z]
  simp only [u887, u886, u885, u884, u883, u882, u881, u880, u879, u878, sub_eq_add_neg, ]

theorem orientation_435_identity (z : Root.Vector) :
    u3189 z = ((weightedCenters z 23).1-(weightedCenters z 17).1)*((weightedCenters z 24).2-(weightedCenters z 17).2)-((weightedCenters z 23).2-(weightedCenters z 17).2)*((weightedCenters z 24).1-(weightedCenters z 17).1) := by
  rw [← center17_binding z, ← center23_binding z, ← center24_binding z]
  simp only [u3189, u3188, u3187, u3186, u915, u883, u882, u880, u878, sub_eq_add_neg, ]

theorem orientation_436_identity (z : Root.Vector) :
    u921 z = ((weightedCenters z 24).1-(weightedCenters z 17).1)*((weightedCenters z 25).2-(weightedCenters z 17).2)-((weightedCenters z 24).2-(weightedCenters z 17).2)*((weightedCenters z 25).1-(weightedCenters z 17).1) := by
  rw [← center17_binding z, ← center24_binding z, ← center25_binding z]
  simp only [u921, u920, u919, u918, u917, u916, u915, u882, u880, u878, sub_eq_add_neg, ]

theorem orientation_437_identity (z : Root.Vector) :
    u3195 z = ((weightedAnchors z 0).1-(weightedCenters z 0).1)*((weightedCenters z 1).2-(weightedCenters z 0).2)-((weightedAnchors z 0).2-(weightedCenters z 0).2)*((weightedCenters z 1).1-(weightedCenters z 0).1) := by
  rw [← center0_binding z, ← anchor0_binding z, ← center1_binding z]
  simp only [u3195, u3194, u3193, u3192, u3191, u3190, u316, u315, u314, u313, sub_eq_add_neg, ]

theorem orientation_438_identity (z : Root.Vector) :
    u3201 z = ((weightedAnchors z 14).1-(weightedCenters z 0).1)*((weightedAnchors z 0).2-(weightedCenters z 0).2)-((weightedAnchors z 14).2-(weightedCenters z 0).2)*((weightedAnchors z 0).1-(weightedCenters z 0).1) := by
  rw [← center0_binding z, ← anchor14_binding z, ← anchor0_binding z]
  simp only [u3201, u3200, u3199, u3198, u3197, u3196, u3191, u3190, u315, u313, sub_eq_add_neg, ]

theorem orientation_439_identity (z : Root.Vector) :
    u3206 z = ((weightedAnchors z 1).1-(weightedCenters z 1).1)*((weightedCenters z 2).2-(weightedCenters z 1).2)-((weightedAnchors z 1).2-(weightedCenters z 1).2)*((weightedCenters z 2).1-(weightedCenters z 1).1) := by
  rw [← center1_binding z, ← anchor1_binding z, ← center2_binding z]
  simp only [u3206, u3205, u3204, u3203, u3202, u3196, u3106, u3096, u2991, u313, sub_eq_add_neg, ]

theorem orientation_440_identity (z : Root.Vector) :
    u3211 z = ((weightedAnchors z 0).1-(weightedCenters z 1).1)*((weightedAnchors z 1).2-(weightedCenters z 1).2)-((weightedAnchors z 0).2-(weightedCenters z 1).2)*((weightedAnchors z 1).1-(weightedCenters z 1).1) := by
  rw [← center1_binding z, ← anchor0_binding z, ← anchor1_binding z]
  simp only [u3211, u3210, u3209, u3208, u3207, u3202, u3196, u3190, u2991, u313, sub_eq_add_neg, ]

theorem orientation_441_identity (z : Root.Vector) :
    u3217 z = ((weightedAnchors z 2).1-(weightedCenters z 2).1)*((weightedCenters z 3).2-(weightedCenters z 2).2)-((weightedAnchors z 2).2-(weightedCenters z 2).2)*((weightedCenters z 3).1-(weightedCenters z 2).1) := by
  rw [← center2_binding z, ← anchor2_binding z, ← center3_binding z]
  simp only [u3217, u3216, u3215, u3214, u3213, u3212, u371, u370, u369, u368, sub_eq_add_neg, ]

theorem orientation_442_identity (z : Root.Vector) :
    u3222 z = ((weightedAnchors z 1).1-(weightedCenters z 2).1)*((weightedAnchors z 2).2-(weightedCenters z 2).2)-((weightedAnchors z 1).2-(weightedCenters z 2).2)*((weightedAnchors z 2).1-(weightedCenters z 2).1) := by
  rw [← center2_binding z, ← anchor1_binding z, ← anchor2_binding z]
  simp only [u3222, u3221, u3220, u3219, u3218, u3213, u3212, u3006, u370, u368, sub_eq_add_neg, ]

theorem orientation_443_identity (z : Root.Vector) :
    u3228 z = ((weightedAnchors z 3).1-(weightedCenters z 3).1)*((weightedCenters z 4).2-(weightedCenters z 3).2)-((weightedAnchors z 3).2-(weightedCenters z 3).2)*((weightedCenters z 4).1-(weightedCenters z 3).1) := by
  rw [← center3_binding z, ← anchor3_binding z, ← center4_binding z]
  simp only [u3228, u3227, u3226, u3225, u3224, u3223, u405, u404, u403, u402, sub_eq_add_neg, ]

theorem orientation_444_identity (z : Root.Vector) :
    u3234 z = ((weightedAnchors z 2).1-(weightedCenters z 3).1)*((weightedAnchors z 3).2-(weightedCenters z 3).2)-((weightedAnchors z 2).2-(weightedCenters z 3).2)*((weightedAnchors z 3).1-(weightedCenters z 3).1) := by
  rw [← center3_binding z, ← anchor2_binding z, ← anchor3_binding z]
  simp only [u3234, u3233, u3232, u3231, u3230, u3229, u3224, u3223, u404, u402, sub_eq_add_neg, ]

theorem orientation_445_identity (z : Root.Vector) :
    u3240 z = ((weightedAnchors z 4).1-(weightedCenters z 4).1)*((weightedCenters z 5).2-(weightedCenters z 4).2)-((weightedAnchors z 4).2-(weightedCenters z 4).2)*((weightedCenters z 5).1-(weightedCenters z 4).1) := by
  rw [← center4_binding z, ← anchor4_binding z, ← center5_binding z]
  simp only [u3240, u3239, u3238, u3237, u3236, u3235, u3120, u2798, u2301, u613, sub_eq_add_neg, ]

theorem orientation_446_identity (z : Root.Vector) :
    u3246 z = ((weightedAnchors z 3).1-(weightedCenters z 4).1)*((weightedAnchors z 4).2-(weightedCenters z 4).2)-((weightedAnchors z 3).2-(weightedCenters z 4).2)*((weightedAnchors z 4).1-(weightedCenters z 4).1) := by
  rw [← center4_binding z, ← anchor3_binding z, ← anchor4_binding z]
  simp only [u3246, u3245, u3244, u3243, u3242, u3241, u3236, u3235, u2798, u613, sub_eq_add_neg, ]

theorem orientation_447_identity (z : Root.Vector) :
    u3252 z = ((weightedAnchors z 5).1-(weightedCenters z 5).1)*((weightedCenters z 6).2-(weightedCenters z 5).2)-((weightedAnchors z 5).2-(weightedCenters z 5).2)*((weightedCenters z 6).1-(weightedCenters z 5).1) := by
  rw [← center5_binding z, ← anchor5_binding z, ← center6_binding z]
  simp only [u3252, u3251, u3250, u3249, u3248, u3247, u453, u452, u451, u450, sub_eq_add_neg, ]

theorem orientation_448_identity (z : Root.Vector) :
    u3258 z = ((weightedAnchors z 4).1-(weightedCenters z 5).1)*((weightedAnchors z 5).2-(weightedCenters z 5).2)-((weightedAnchors z 4).2-(weightedCenters z 5).2)*((weightedAnchors z 5).1-(weightedCenters z 5).1) := by
  rw [← center5_binding z, ← anchor4_binding z, ← anchor5_binding z]
  simp only [u3258, u3257, u3256, u3255, u3254, u3253, u3248, u3247, u452, u450, sub_eq_add_neg, ]

theorem orientation_449_identity (z : Root.Vector) :
    u3264 z = ((weightedAnchors z 6).1-(weightedCenters z 6).1)*((weightedCenters z 7).2-(weightedCenters z 6).2)-((weightedAnchors z 6).2-(weightedCenters z 6).2)*((weightedCenters z 7).1-(weightedCenters z 6).1) := by
  rw [← center6_binding z, ← anchor6_binding z, ← center7_binding z]
  simp only [u3264, u3263, u3262, u3261, u3260, u3259, u3129, u2690, u2449, u576, sub_eq_add_neg, ]

theorem orientation_450_identity (z : Root.Vector) :
    u3270 z = ((weightedAnchors z 5).1-(weightedCenters z 6).1)*((weightedAnchors z 6).2-(weightedCenters z 6).2)-((weightedAnchors z 5).2-(weightedCenters z 6).2)*((weightedAnchors z 6).1-(weightedCenters z 6).1) := by
  rw [← center6_binding z, ← anchor5_binding z, ← anchor6_binding z]
  simp only [u3270, u3269, u3268, u3267, u3266, u3265, u3260, u3259, u2690, u576, sub_eq_add_neg, ]

theorem orientation_451_identity (z : Root.Vector) :
    u3276 z = ((weightedAnchors z 7).1-(weightedCenters z 7).1)*((weightedCenters z 8).2-(weightedCenters z 7).2)-((weightedAnchors z 7).2-(weightedCenters z 7).2)*((weightedCenters z 8).1-(weightedCenters z 7).1) := by
  rw [← center7_binding z, ← anchor7_binding z, ← center8_binding z]
  simp only [u3276, u3275, u3274, u3273, u3272, u3271, u503, u502, u501, u500, sub_eq_add_neg, ]

theorem orientation_452_identity (z : Root.Vector) :
    u3282 z = ((weightedAnchors z 6).1-(weightedCenters z 7).1)*((weightedAnchors z 7).2-(weightedCenters z 7).2)-((weightedAnchors z 6).2-(weightedCenters z 7).2)*((weightedAnchors z 7).1-(weightedCenters z 7).1) := by
  rw [← center7_binding z, ← anchor6_binding z, ← anchor7_binding z]
  simp only [u3282, u3281, u3280, u3279, u3278, u3277, u3272, u3271, u502, u500, sub_eq_add_neg, ]

theorem orientation_453_identity (z : Root.Vector) :
    u3288 z = ((weightedAnchors z 8).1-(weightedCenters z 8).1)*((weightedCenters z 9).2-(weightedCenters z 8).2)-((weightedAnchors z 8).2-(weightedCenters z 8).2)*((weightedCenters z 9).1-(weightedCenters z 8).1) := by
  rw [← center8_binding z, ← anchor8_binding z, ← center9_binding z]
  simp only [u3288, u3287, u3286, u3285, u3284, u3283, u537, u536, u535, u534, sub_eq_add_neg, ]

theorem orientation_454_identity (z : Root.Vector) :
    u3293 z = ((weightedAnchors z 7).1-(weightedCenters z 8).1)*((weightedAnchors z 8).2-(weightedCenters z 8).2)-((weightedAnchors z 7).2-(weightedCenters z 8).2)*((weightedAnchors z 8).1-(weightedCenters z 8).1) := by
  rw [← center8_binding z, ← anchor7_binding z, ← anchor8_binding z]
  simp only [u3293, u3292, u3291, u3290, u3289, u3284, u3283, u536, u534, sub_eq_add_neg, ]

theorem orientation_455_identity (z : Root.Vector) :
    u3298 z = ((weightedAnchors z 9).1-(weightedCenters z 9).1)*((weightedCenters z 10).2-(weightedCenters z 9).2)-((weightedAnchors z 9).2-(weightedCenters z 9).2)*((weightedCenters z 10).1-(weightedCenters z 9).1) := by
  rw [← center9_binding z, ← anchor9_binding z, ← center10_binding z]
  simp only [u3298, u3297, u3296, u3295, u3294, u3277, u3143, u2604, u2499, u500, sub_eq_add_neg, ]

theorem orientation_456_identity (z : Root.Vector) :
    u3303 z = ((weightedAnchors z 8).1-(weightedCenters z 9).1)*((weightedAnchors z 9).2-(weightedCenters z 9).2)-((weightedAnchors z 8).2-(weightedCenters z 9).2)*((weightedAnchors z 9).1-(weightedCenters z 9).1) := by
  rw [← center9_binding z, ← anchor8_binding z, ← anchor9_binding z]
  simp only [u3303, u3302, u3301, u3300, u3299, u3294, u3277, u3271, u2499, u500, sub_eq_add_neg, ]

theorem orientation_457_identity (z : Root.Vector) :
    u3309 z = ((weightedAnchors z 10).1-(weightedCenters z 10).1)*((weightedCenters z 11).2-(weightedCenters z 10).2)-((weightedAnchors z 10).2-(weightedCenters z 10).2)*((weightedCenters z 11).1-(weightedCenters z 10).1) := by
  rw [← center10_binding z, ← anchor10_binding z, ← center11_binding z]
  simp only [u3309, u3308, u3307, u3306, u3305, u3304, u579, u578, u577, u576, sub_eq_add_neg, ]

theorem orientation_458_identity (z : Root.Vector) :
    u3314 z = ((weightedAnchors z 9).1-(weightedCenters z 10).1)*((weightedAnchors z 10).2-(weightedCenters z 10).2)-((weightedAnchors z 9).2-(weightedCenters z 10).2)*((weightedAnchors z 10).1-(weightedCenters z 10).1) := by
  rw [← center10_binding z, ← anchor9_binding z, ← anchor10_binding z]
  simp only [u3314, u3313, u3312, u3311, u3310, u3305, u3304, u3259, u578, u576, sub_eq_add_neg, ]

theorem orientation_459_identity (z : Root.Vector) :
    u3319 z = ((weightedAnchors z 11).1-(weightedCenters z 11).1)*((weightedCenters z 12).2-(weightedCenters z 11).2)-((weightedAnchors z 11).2-(weightedCenters z 11).2)*((weightedCenters z 12).1-(weightedCenters z 11).1) := by
  rw [← center11_binding z, ← anchor11_binding z, ← center12_binding z]
  simp only [u3319, u3318, u3317, u3316, u3315, u3253, u3152, u2743, u2392, u450, sub_eq_add_neg, ]

theorem orientation_460_identity (z : Root.Vector) :
    u3325 z = ((weightedAnchors z 10).1-(weightedCenters z 11).1)*((weightedAnchors z 11).2-(weightedCenters z 11).2)-((weightedAnchors z 10).2-(weightedCenters z 11).2)*((weightedAnchors z 11).1-(weightedCenters z 11).1) := by
  rw [← center11_binding z, ← anchor10_binding z, ← anchor11_binding z]
  simp only [u3325, u3324, u3323, u3322, u3321, u3320, u3315, u3253, u2392, u450, sub_eq_add_neg, ]

theorem orientation_461_identity (z : Root.Vector) :
    u3330 z = ((weightedAnchors z 12).1-(weightedCenters z 12).1)*((weightedCenters z 13).2-(weightedCenters z 12).2)-((weightedAnchors z 12).2-(weightedCenters z 12).2)*((weightedCenters z 13).1-(weightedCenters z 12).1) := by
  rw [← center12_binding z, ← anchor12_binding z, ← center13_binding z]
  simp only [u3330, u3329, u3328, u3327, u3326, u3241, u616, u615, u614, u613, sub_eq_add_neg, ]

theorem orientation_462_identity (z : Root.Vector) :
    u3335 z = ((weightedAnchors z 11).1-(weightedCenters z 12).1)*((weightedAnchors z 12).2-(weightedCenters z 12).2)-((weightedAnchors z 11).2-(weightedCenters z 12).2)*((weightedAnchors z 12).1-(weightedCenters z 12).1) := by
  rw [← center12_binding z, ← anchor11_binding z, ← anchor12_binding z]
  simp only [u3335, u3334, u3333, u3332, u3331, u3326, u3241, u3235, u615, u613, sub_eq_add_neg, ]

theorem orientation_463_identity (z : Root.Vector) :
    u3341 z = ((weightedAnchors z 13).1-(weightedCenters z 13).1)*((weightedCenters z 14).2-(weightedCenters z 13).2)-((weightedAnchors z 13).2-(weightedCenters z 13).2)*((weightedCenters z 14).1-(weightedCenters z 13).1) := by
  rw [← center13_binding z, ← anchor13_binding z, ← center14_binding z]
  simp only [u3341, u3340, u3339, u3338, u3337, u3336, u650, u649, u648, u647, sub_eq_add_neg, ]

theorem orientation_464_identity (z : Root.Vector) :
    u3347 z = ((weightedAnchors z 12).1-(weightedCenters z 13).1)*((weightedAnchors z 13).2-(weightedCenters z 13).2)-((weightedAnchors z 12).2-(weightedCenters z 13).2)*((weightedAnchors z 13).1-(weightedCenters z 13).1) := by
  rw [← center13_binding z, ← anchor12_binding z, ← anchor13_binding z]
  simp only [u3347, u3346, u3345, u3344, u3343, u3342, u3337, u3336, u649, u647, sub_eq_add_neg, ]

theorem orientation_465_identity (z : Root.Vector) :
    u3351 z = ((weightedCenters z 14).1-(weightedCenters z 0).1)*((weightedAnchors z 14).2-(weightedCenters z 0).2)-((weightedCenters z 14).2-(weightedCenters z 0).2)*((weightedAnchors z 14).1-(weightedCenters z 0).1) := by
  rw [← center0_binding z, ← center14_binding z, ← anchor14_binding z]
  simp only [u3351, u3350, u3349, u3348, u3197, u3196, u3097, u3096, u315, u313, sub_eq_add_neg, ]

theorem orientation_466_identity (z : Root.Vector) :
    u3356 z = ((weightedAnchors z 13).1-(weightedCenters z 14).1)*((weightedAnchors z 14).2-(weightedCenters z 14).2)-((weightedAnchors z 13).2-(weightedCenters z 14).2)*((weightedAnchors z 14).1-(weightedCenters z 14).1) := by
  rw [← center14_binding z, ← anchor13_binding z, ← anchor14_binding z]
  simp only [u3356, u3355, u3354, u3353, u3352, u3212, u3007, u3006, u2188, u368, sub_eq_add_neg, ]

theorem arc_0_identity (z : Root.Vector) : u3360 z = (weightedAnchors z 0).1*(weightedAnchors z 1).2-(weightedAnchors z 0).2*(weightedAnchors z 1).1 := by
  rw [← anchor0_binding z,← anchor1_binding z]
  simp only [u3360, u3359, u3358, u3357, sub_eq_add_neg, ]

theorem arc_1_identity (z : Root.Vector) : u3364 z = (weightedAnchors z 1).1*(weightedAnchors z 2).2-(weightedAnchors z 1).2*(weightedAnchors z 2).1 := by
  rw [← anchor1_binding z,← anchor2_binding z]
  simp only [u3364, u3363, u3362, u3361, sub_eq_add_neg, ]

theorem arc_2_identity (z : Root.Vector) : u3368 z = (weightedAnchors z 2).1*(weightedAnchors z 3).2-(weightedAnchors z 2).2*(weightedAnchors z 3).1 := by
  rw [← anchor2_binding z,← anchor3_binding z]
  simp only [u3368, u3367, u3366, u3365, sub_eq_add_neg, ]

theorem arc_3_identity (z : Root.Vector) : u3372 z = (weightedAnchors z 3).1*(weightedAnchors z 4).2-(weightedAnchors z 3).2*(weightedAnchors z 4).1 := by
  rw [← anchor3_binding z,← anchor4_binding z]
  simp only [u3372, u3371, u3370, u3369, sub_eq_add_neg, ]

theorem arc_4_identity (z : Root.Vector) : u3376 z = (weightedAnchors z 4).1*(weightedAnchors z 5).2-(weightedAnchors z 4).2*(weightedAnchors z 5).1 := by
  rw [← anchor4_binding z,← anchor5_binding z]
  simp only [u3376, u3375, u3374, u3373, sub_eq_add_neg, ]

theorem arc_5_identity (z : Root.Vector) : u3380 z = (weightedAnchors z 5).1*(weightedAnchors z 6).2-(weightedAnchors z 5).2*(weightedAnchors z 6).1 := by
  rw [← anchor5_binding z,← anchor6_binding z]
  simp only [u3380, u3379, u3378, u3377, sub_eq_add_neg, ]

theorem arc_6_identity (z : Root.Vector) : u3384 z = (weightedAnchors z 6).1*(weightedAnchors z 7).2-(weightedAnchors z 6).2*(weightedAnchors z 7).1 := by
  rw [← anchor6_binding z,← anchor7_binding z]
  simp only [u3384, u3383, u3382, u3381, sub_eq_add_neg, ]

theorem arc_7_identity (z : Root.Vector) : u3388 z = (weightedAnchors z 7).1*(weightedAnchors z 8).2-(weightedAnchors z 7).2*(weightedAnchors z 8).1 := by
  rw [← anchor7_binding z,← anchor8_binding z]
  simp only [u3388, u3387, u3386, u3385, sub_eq_add_neg, ]

theorem arc_8_identity (z : Root.Vector) : u3392 z = (weightedAnchors z 8).1*(weightedAnchors z 9).2-(weightedAnchors z 8).2*(weightedAnchors z 9).1 := by
  rw [← anchor8_binding z,← anchor9_binding z]
  simp only [u3392, u3391, u3390, u3389, sub_eq_add_neg, ]

theorem arc_9_identity (z : Root.Vector) : u3396 z = (weightedAnchors z 9).1*(weightedAnchors z 10).2-(weightedAnchors z 9).2*(weightedAnchors z 10).1 := by
  rw [← anchor9_binding z,← anchor10_binding z]
  simp only [u3396, u3395, u3394, u3393, sub_eq_add_neg, ]

theorem arc_10_identity (z : Root.Vector) : u3400 z = (weightedAnchors z 10).1*(weightedAnchors z 11).2-(weightedAnchors z 10).2*(weightedAnchors z 11).1 := by
  rw [← anchor10_binding z,← anchor11_binding z]
  simp only [u3400, u3399, u3398, u3397, sub_eq_add_neg, ]

theorem arc_11_identity (z : Root.Vector) : u3404 z = (weightedAnchors z 11).1*(weightedAnchors z 12).2-(weightedAnchors z 11).2*(weightedAnchors z 12).1 := by
  rw [← anchor11_binding z,← anchor12_binding z]
  simp only [u3404, u3403, u3402, u3401, sub_eq_add_neg, ]

theorem arc_12_identity (z : Root.Vector) : u3408 z = (weightedAnchors z 12).1*(weightedAnchors z 13).2-(weightedAnchors z 12).2*(weightedAnchors z 13).1 := by
  rw [← anchor12_binding z,← anchor13_binding z]
  simp only [u3408, u3407, u3406, u3405, sub_eq_add_neg, ]

theorem arc_13_identity (z : Root.Vector) : u3412 z = (weightedAnchors z 13).1*(weightedAnchors z 14).2-(weightedAnchors z 13).2*(weightedAnchors z 14).1 := by
  rw [← anchor13_binding z,← anchor14_binding z]
  simp only [u3412, u3411, u3410, u3409, sub_eq_add_neg, ]

theorem arc_14_identity (z : Root.Vector) : u3416 z = (weightedAnchors z 14).1*(weightedAnchors z 0).2-(weightedAnchors z 14).2*(weightedAnchors z 0).1 := by
  rw [← anchor14_binding z,← anchor0_binding z]
  simp only [u3416, u3415, u3414, u3413, sub_eq_add_neg, ]

theorem inactive_0_0_identity (z : Root.Vector) :
    u3425 z = (z 4)^2-weightedDist (weightedWitnesses z 0) (weightedCenters z 0) := by
  rw [← witness0_binding z,← center0_binding z]
  simp only [u3425, u3424, u3423, u3422, u3421, u3420, u3419, u3418, u3417, u315, u313, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_0_1_identity (z : Root.Vector) :
    u3431 z = (z 4)^2-weightedDist (weightedWitnesses z 0) (weightedCenters z 1) := by
  rw [← witness0_binding z,← center1_binding z]
  simp only [u3431, u3430, u3429, u3428, u3427, u3426, u3420, u3418, u3417, u2991, u313, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_0_2_identity (z : Root.Vector) :
    u3439 z = (z 4)^2-weightedDist (weightedWitnesses z 0) (weightedCenters z 19) := by
  rw [← witness0_binding z,← center19_binding z]
  simp only [u3439, u3438, u3437, u3436, u3435, u3434, u3433, u3432, u3417, u1882, u1880, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_5_0_identity (z : Root.Vector) :
    u3447 z = (z 4)^2-weightedDist (weightedWitnesses z 5) (weightedCenters z 2) := by
  rw [← witness5_binding z,← center2_binding z]
  simp only [u3447, u3446, u3445, u3444, u3443, u3442, u3441, u3440, u3417, u370, u368, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_5_1_identity (z : Root.Vector) :
    u3455 z = (z 4)^2-weightedDist (weightedWitnesses z 5) (weightedCenters z 3) := by
  rw [← witness5_binding z,← center3_binding z]
  simp only [u3455, u3454, u3453, u3452, u3451, u3450, u3449, u3448, u3417, u404, u402, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_5_2_identity (z : Root.Vector) :
    u3463 z = (z 4)^2-weightedDist (weightedWitnesses z 5) (weightedCenters z 20) := by
  rw [← witness5_binding z,← center20_binding z]
  simp only [u3463, u3462, u3461, u3460, u3459, u3458, u3457, u3456, u3417, u1807, u1805, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_6_0_identity (z : Root.Vector) :
    u3471 z = (z 4)^2-weightedDist (weightedWitnesses z 6) (weightedCenters z 3) := by
  rw [← witness6_binding z,← center3_binding z]
  simp only [u3471, u3470, u3469, u3468, u3467, u3466, u3465, u3464, u3417, u404, u402, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_6_1_identity (z : Root.Vector) :
    u3479 z = (z 4)^2-weightedDist (weightedWitnesses z 6) (weightedCenters z 4) := by
  rw [← witness6_binding z,← center4_binding z]
  simp only [u3479, u3478, u3477, u3476, u3475, u3474, u3473, u3472, u3417, u2798, u613, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_6_2_identity (z : Root.Vector) :
    u3487 z = (z 4)^2-weightedDist (weightedWitnesses z 6) (weightedCenters z 21) := by
  rw [← witness6_binding z,← center21_binding z]
  simp only [u3487, u3486, u3485, u3484, u3483, u3482, u3481, u3480, u3417, u1782, u1304, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_9_0_identity (z : Root.Vector) :
    u3495 z = (z 4)^2-weightedDist (weightedWitnesses z 9) (weightedCenters z 5) := by
  rw [← witness9_binding z,← center5_binding z]
  simp only [u3495, u3494, u3493, u3492, u3491, u3490, u3489, u3488, u3417, u452, u450, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_9_1_identity (z : Root.Vector) :
    u3503 z = (z 4)^2-weightedDist (weightedWitnesses z 9) (weightedCenters z 6) := by
  rw [← witness9_binding z,← center6_binding z]
  simp only [u3503, u3502, u3501, u3500, u3499, u3498, u3497, u3496, u3417, u2690, u576, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_9_2_identity (z : Root.Vector) :
    u3511 z = (z 4)^2-weightedDist (weightedWitnesses z 9) (weightedCenters z 22) := by
  rw [← witness9_binding z,← center22_binding z]
  simp only [u3511, u3510, u3509, u3508, u3507, u3506, u3505, u3504, u3417, u1686, u1684, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_13_0_identity (z : Root.Vector) :
    u3519 z = (z 4)^2-weightedDist (weightedWitnesses z 13) (weightedCenters z 7) := by
  rw [← witness13_binding z,← center7_binding z]
  simp only [u3519, u3518, u3517, u3516, u3515, u3514, u3513, u3512, u3417, u502, u500, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_13_1_identity (z : Root.Vector) :
    u3527 z = (z 4)^2-weightedDist (weightedWitnesses z 13) (weightedCenters z 8) := by
  rw [← witness13_binding z,← center8_binding z]
  simp only [u3527, u3526, u3525, u3524, u3523, u3522, u3521, u3520, u3417, u536, u534, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_13_2_identity (z : Root.Vector) :
    u3535 z = (z 4)^2-weightedDist (weightedWitnesses z 13) (weightedCenters z 23) := by
  rw [← witness13_binding z,← center23_binding z]
  simp only [u3535, u3534, u3533, u3532, u3531, u3530, u3529, u3528, u3417, u1573, u1517, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_14_0_identity (z : Root.Vector) :
    u3543 z = (z 4)^2-weightedDist (weightedWitnesses z 14) (weightedCenters z 8) := by
  rw [← witness14_binding z,← center8_binding z]
  simp only [u3543, u3542, u3541, u3540, u3539, u3538, u3537, u3536, u3417, u536, u534, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_14_1_identity (z : Root.Vector) :
    u3551 z = (z 4)^2-weightedDist (weightedWitnesses z 14) (weightedCenters z 9) := by
  rw [← witness14_binding z,← center9_binding z]
  simp only [u3551, u3550, u3549, u3548, u3547, u3546, u3545, u3544, u3417, u2499, u500, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_14_2_identity (z : Root.Vector) :
    u3559 z = (z 4)^2-weightedDist (weightedWitnesses z 14) (weightedCenters z 24) := by
  rw [← witness14_binding z,← center24_binding z]
  simp only [u3559, u3558, u3557, u3556, u3555, u3554, u3553, u3552, u3417, u1519, u1517, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_17_0_identity (z : Root.Vector) :
    u3567 z = (z 4)^2-weightedDist (weightedWitnesses z 17) (weightedCenters z 10) := by
  rw [← witness17_binding z,← center10_binding z]
  simp only [u3567, u3566, u3565, u3564, u3563, u3562, u3561, u3560, u3417, u578, u576, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_17_1_identity (z : Root.Vector) :
    u3575 z = (z 4)^2-weightedDist (weightedWitnesses z 17) (weightedCenters z 11) := by
  rw [← witness17_binding z,← center11_binding z]
  simp only [u3575, u3574, u3573, u3572, u3571, u3570, u3569, u3568, u3417, u2392, u450, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_17_2_identity (z : Root.Vector) :
    u3583 z = (z 4)^2-weightedDist (weightedWitnesses z 17) (weightedCenters z 25) := by
  rw [← witness17_binding z,← center25_binding z]
  simp only [u3583, u3582, u3581, u3580, u3579, u3578, u3577, u3576, u3417, u1419, u1417, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_21_0_identity (z : Root.Vector) :
    u3591 z = (z 4)^2-weightedDist (weightedWitnesses z 21) (weightedCenters z 12) := by
  rw [← witness21_binding z,← center12_binding z]
  simp only [u3591, u3590, u3589, u3588, u3587, u3586, u3585, u3584, u3417, u615, u613, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_21_1_identity (z : Root.Vector) :
    u3599 z = (z 4)^2-weightedDist (weightedWitnesses z 21) (weightedCenters z 13) := by
  rw [← witness21_binding z,← center13_binding z]
  simp only [u3599, u3598, u3597, u3596, u3595, u3594, u3593, u3592, u3417, u649, u647, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_21_2_identity (z : Root.Vector) :
    u3607 z = (z 4)^2-weightedDist (weightedWitnesses z 21) (weightedCenters z 26) := by
  rw [← witness21_binding z,← center26_binding z]
  simp only [u3607, u3606, u3605, u3604, u3603, u3602, u3601, u3600, u3417, u1306, u1304, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_22_0_identity (z : Root.Vector) :
    u3615 z = (z 4)^2-weightedDist (weightedWitnesses z 22) (weightedCenters z 13) := by
  rw [← witness22_binding z,← center13_binding z]
  simp only [u3615, u3614, u3613, u3612, u3611, u3610, u3609, u3608, u3417, u649, u647, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_22_1_identity (z : Root.Vector) :
    u3623 z = (z 4)^2-weightedDist (weightedWitnesses z 22) (weightedCenters z 14) := by
  rw [← witness22_binding z,← center14_binding z]
  simp only [u3623, u3622, u3621, u3620, u3619, u3618, u3617, u3616, u3417, u2188, u368, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_22_2_identity (z : Root.Vector) :
    u3631 z = (z 4)^2-weightedDist (weightedWitnesses z 22) (weightedCenters z 18) := by
  rw [← witness22_binding z,← center18_binding z]
  simp only [u3631, u3630, u3629, u3628, u3627, u3626, u3625, u3624, u3417, u2109, u1805, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_24_0_identity (z : Root.Vector) :
    u3639 z = (z 4)^2-weightedDist (weightedWitnesses z 24) (weightedCenters z 15) := by
  rw [← witness24_binding z,← center15_binding z]
  simp only [u3639, u3638, u3637, u3636, u3635, u3634, u3633, u3632, u3417, u686, u684, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_24_1_identity (z : Root.Vector) :
    u3647 z = (z 4)^2-weightedDist (weightedWitnesses z 24) (weightedCenters z 16) := by
  rw [← witness24_binding z,← center16_binding z]
  simp only [u3647, u3646, u3645, u3644, u3643, u3642, u3641, u3640, u3417, u806, u804, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_24_2_identity (z : Root.Vector) :
    u3655 z = (z 4)^2-weightedDist (weightedWitnesses z 24) (weightedCenters z 17) := by
  rw [← witness24_binding z,← center17_binding z]
  simp only [u3655, u3654, u3653, u3652, u3651, u3650, u3649, u3648, u3417, u880, u878, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_27_0_identity (z : Root.Vector) :
    u3663 z = (z 4)^2-weightedDist (weightedWitnesses z 27) (weightedCenters z 15) := by
  rw [← witness27_binding z,← center15_binding z]
  simp only [u3663, u3662, u3661, u3660, u3659, u3658, u3657, u3656, u3417, u686, u684, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_27_1_identity (z : Root.Vector) :
    u3671 z = (z 4)^2-weightedDist (weightedWitnesses z 27) (weightedCenters z 18) := by
  rw [← witness27_binding z,← center18_binding z]
  simp only [u3671, u3670, u3669, u3668, u3667, u3666, u3665, u3664, u3417, u2109, u1805, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_27_2_identity (z : Root.Vector) :
    u3679 z = (z 4)^2-weightedDist (weightedWitnesses z 27) (weightedCenters z 19) := by
  rw [← witness27_binding z,← center19_binding z]
  simp only [u3679, u3678, u3677, u3676, u3675, u3674, u3673, u3672, u3417, u1882, u1880, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_29_0_identity (z : Root.Vector) :
    u3687 z = (z 4)^2-weightedDist (weightedWitnesses z 29) (weightedCenters z 15) := by
  rw [← witness29_binding z,← center15_binding z]
  simp only [u3687, u3686, u3685, u3684, u3683, u3682, u3681, u3680, u3417, u686, u684, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_29_1_identity (z : Root.Vector) :
    u3695 z = (z 4)^2-weightedDist (weightedWitnesses z 29) (weightedCenters z 25) := by
  rw [← witness29_binding z,← center25_binding z]
  simp only [u3695, u3694, u3693, u3692, u3691, u3690, u3689, u3688, u3417, u1419, u1417, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_29_2_identity (z : Root.Vector) :
    u3703 z = (z 4)^2-weightedDist (weightedWitnesses z 29) (weightedCenters z 26) := by
  rw [← witness29_binding z,← center26_binding z]
  simp only [u3703, u3702, u3701, u3700, u3699, u3698, u3697, u3696, u3417, u1306, u1304, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_31_0_identity (z : Root.Vector) :
    u3711 z = (z 4)^2-weightedDist (weightedWitnesses z 31) (weightedCenters z 16) := by
  rw [← witness31_binding z,← center16_binding z]
  simp only [u3711, u3710, u3709, u3708, u3707, u3706, u3705, u3704, u3417, u806, u804, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_31_1_identity (z : Root.Vector) :
    u3719 z = (z 4)^2-weightedDist (weightedWitnesses z 31) (weightedCenters z 19) := by
  rw [← witness31_binding z,← center19_binding z]
  simp only [u3719, u3718, u3717, u3716, u3715, u3714, u3713, u3712, u3417, u1882, u1880, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_31_2_identity (z : Root.Vector) :
    u3727 z = (z 4)^2-weightedDist (weightedWitnesses z 31) (weightedCenters z 20) := by
  rw [← witness31_binding z,← center20_binding z]
  simp only [u3727, u3726, u3725, u3724, u3723, u3722, u3721, u3720, u3417, u1807, u1805, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_33_0_identity (z : Root.Vector) :
    u3735 z = (z 4)^2-weightedDist (weightedWitnesses z 33) (weightedCenters z 16) := by
  rw [← witness33_binding z,← center16_binding z]
  simp only [u3735, u3734, u3733, u3732, u3731, u3730, u3729, u3728, u3417, u806, u804, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_33_1_identity (z : Root.Vector) :
    u3743 z = (z 4)^2-weightedDist (weightedWitnesses z 33) (weightedCenters z 21) := by
  rw [← witness33_binding z,← center21_binding z]
  simp only [u3743, u3742, u3741, u3740, u3739, u3738, u3737, u3736, u3417, u1782, u1304, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_33_2_identity (z : Root.Vector) :
    u3751 z = (z 4)^2-weightedDist (weightedWitnesses z 33) (weightedCenters z 22) := by
  rw [← witness33_binding z,← center22_binding z]
  simp only [u3751, u3750, u3749, u3748, u3747, u3746, u3745, u3744, u3417, u1686, u1684, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_34_0_identity (z : Root.Vector) :
    u3759 z = (z 4)^2-weightedDist (weightedWitnesses z 34) (weightedCenters z 17) := by
  rw [← witness34_binding z,← center17_binding z]
  simp only [u3759, u3758, u3757, u3756, u3755, u3754, u3753, u3752, u3417, u880, u878, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_34_1_identity (z : Root.Vector) :
    u3767 z = (z 4)^2-weightedDist (weightedWitnesses z 34) (weightedCenters z 22) := by
  rw [← witness34_binding z,← center22_binding z]
  simp only [u3767, u3766, u3765, u3764, u3763, u3762, u3761, u3760, u3417, u1686, u1684, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_34_2_identity (z : Root.Vector) :
    u3775 z = (z 4)^2-weightedDist (weightedWitnesses z 34) (weightedCenters z 23) := by
  rw [← witness34_binding z,← center23_binding z]
  simp only [u3775, u3774, u3773, u3772, u3771, u3770, u3769, u3768, u3417, u1573, u1517, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_36_0_identity (z : Root.Vector) :
    u3783 z = (z 4)^2-weightedDist (weightedWitnesses z 36) (weightedCenters z 17) := by
  rw [← witness36_binding z,← center17_binding z]
  simp only [u3783, u3782, u3781, u3780, u3779, u3778, u3777, u3776, u3417, u880, u878, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_36_1_identity (z : Root.Vector) :
    u3791 z = (z 4)^2-weightedDist (weightedWitnesses z 36) (weightedCenters z 24) := by
  rw [← witness36_binding z,← center24_binding z]
  simp only [u3791, u3790, u3789, u3788, u3787, u3786, u3785, u3784, u3417, u1519, u1517, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

theorem inactive_36_2_identity (z : Root.Vector) :
    u3799 z = (z 4)^2-weightedDist (weightedWitnesses z 36) (weightedCenters z 25) := by
  rw [← witness36_binding z,← center25_binding z]
  simp only [u3799, u3798, u3797, u3796, u3795, u3794, u3793, u3792, u3417, u1419, u1417, u12, u4, weightedDist, Rat.cast_ofNat, sub_eq_add_neg, pow_two, ]
  ring

end

end DiskCovering.N27.Upper.Circuit
