module

public import DiskCovering.N27.Upper.Ranges.Block008
meta import DiskCovering.N27.Upper.Ranges.Block008
public import DiskCovering.N27.Upper.RangeData.Block009
meta import DiskCovering.N27.Upper.RangeData.Block009

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block009

def rows : Array IntervalCheckRow.Row := #[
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
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block009

theorem range1152 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1152 (u1152 z) :=
  Interval.add (Block009.row_sound (0 : Fin 128)) (range235 z hz) (range1151 z hz)

theorem range1153 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1153 (u1153 z) :=
  Interval.neg (Block009.row_sound (1 : Fin 128)) (range294 z hz)

theorem range1154 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1154 (u1154 z) :=
  Interval.add (Block009.row_sound (2 : Fin 128)) (range238 z hz) (range1153 z hz)

theorem range1155 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1155 (u1155 z) :=
  Interval.add (Block009.row_sound (3 : Fin 128)) (range258 z hz) (range1151 z hz)

theorem range1156 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1156 (u1156 z) :=
  Interval.add (Block009.row_sound (4 : Fin 128)) (range262 z hz) (range1153 z hz)

theorem range1157 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1157 (u1157 z) :=
  Interval.mul (Block009.row_sound (5 : Fin 128)) (range1152 z hz) (range1156 z hz)

theorem range1158 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1158 (u1158 z) :=
  Interval.mul (Block009.row_sound (6 : Fin 128)) (range1154 z hz) (range1155 z hz)

theorem range1159 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1159 (u1159 z) :=
  Interval.neg (Block009.row_sound (7 : Fin 128)) (range1158 z hz)

theorem range1160 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1160 (u1160 z) :=
  Interval.add (Block009.row_sound (8 : Fin 128)) (range1157 z hz) (range1159 z hz)

theorem range1161 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1161 (u1161 z) :=
  Interval.neg (Block009.row_sound (9 : Fin 128)) (range254 z hz)

theorem range1162 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1162 (u1162 z) :=
  Interval.add (Block009.row_sound (10 : Fin 128)) (range262 z hz) (range1161 z hz)

theorem range1163 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1163 (u1163 z) :=
  Interval.add (Block009.row_sound (11 : Fin 128)) (range238 z hz) (range1161 z hz)

theorem range1164 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1164 (u1164 z) :=
  Interval.mul (Block009.row_sound (12 : Fin 128)) (range1135 z hz) (range1163 z hz)

theorem range1165 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1165 (u1165 z) :=
  Interval.mul (Block009.row_sound (13 : Fin 128)) (range1162 z hz) (range1132 z hz)

theorem range1166 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1166 (u1166 z) :=
  Interval.neg (Block009.row_sound (14 : Fin 128)) (range1165 z hz)

theorem range1167 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1167 (u1167 z) :=
  Interval.add (Block009.row_sound (15 : Fin 128)) (range1164 z hz) (range1166 z hz)

theorem range1168 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1168 (u1168 z) :=
  Interval.add (Block009.row_sound (16 : Fin 128)) (range246 z hz) (range1161 z hz)

theorem range1169 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1169 (u1169 z) :=
  Interval.mul (Block009.row_sound (17 : Fin 128)) (range1132 z hz) (range1168 z hz)

theorem range1170 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1170 (u1170 z) :=
  Interval.mul (Block009.row_sound (18 : Fin 128)) (range1163 z hz) (range1141 z hz)

theorem range1171 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1171 (u1171 z) :=
  Interval.neg (Block009.row_sound (19 : Fin 128)) (range1170 z hz)

theorem range1172 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1172 (u1172 z) :=
  Interval.add (Block009.row_sound (20 : Fin 128)) (range1169 z hz) (range1171 z hz)

theorem range1173 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1173 (u1173 z) :=
  Interval.mul (Block009.row_sound (21 : Fin 128)) (range1135 z hz) (range1168 z hz)

theorem range1174 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1174 (u1174 z) :=
  Interval.mul (Block009.row_sound (22 : Fin 128)) (range1162 z hz) (range1141 z hz)

theorem range1175 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1175 (u1175 z) :=
  Interval.neg (Block009.row_sound (23 : Fin 128)) (range1174 z hz)

theorem range1176 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1176 (u1176 z) :=
  Interval.add (Block009.row_sound (24 : Fin 128)) (range1173 z hz) (range1175 z hz)

theorem range1177 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1177 (u1177 z) :=
  Interval.neg (Block009.row_sound (25 : Fin 128)) (range262 z hz)

theorem range1178 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1178 (u1178 z) :=
  Interval.add (Block009.row_sound (26 : Fin 128)) (range238 z hz) (range1177 z hz)

theorem range1179 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1179 (u1179 z) :=
  Interval.add (Block009.row_sound (27 : Fin 128)) (range242 z hz) (range1111 z hz)

theorem range1180 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1180 (u1180 z) :=
  Interval.add (Block009.row_sound (28 : Fin 128)) (range246 z hz) (range1177 z hz)

theorem range1181 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1181 (u1181 z) :=
  Interval.mul (Block009.row_sound (29 : Fin 128)) (range1112 z hz) (range1180 z hz)

theorem range1182 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1182 (u1182 z) :=
  Interval.mul (Block009.row_sound (30 : Fin 128)) (range1178 z hz) (range1179 z hz)

theorem range1183 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1183 (u1183 z) :=
  Interval.neg (Block009.row_sound (31 : Fin 128)) (range1182 z hz)

theorem range1184 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1184 (u1184 z) :=
  Interval.add (Block009.row_sound (32 : Fin 128)) (range1181 z hz) (range1183 z hz)

theorem range1185 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1185 (u1185 z) :=
  Interval.add (Block009.row_sound (33 : Fin 128)) (range266 z hz) (range1111 z hz)

theorem range1186 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1186 (u1186 z) :=
  Interval.add (Block009.row_sound (34 : Fin 128)) (range289 z hz) (range1177 z hz)

theorem range1187 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1187 (u1187 z) :=
  Interval.add (Block009.row_sound (35 : Fin 128)) (range290 z hz) (range1177 z hz)

theorem range1188 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1188 (u1188 z) :=
  Interval.mul (Block009.row_sound (36 : Fin 128)) (range1185 z hz) (range1187 z hz)

theorem range1189 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1189 (u1189 z) :=
  Interval.mul (Block009.row_sound (37 : Fin 128)) (range1186 z hz) (range1115 z hz)

theorem range1190 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1190 (u1190 z) :=
  Interval.neg (Block009.row_sound (38 : Fin 128)) (range1189 z hz)

theorem range1191 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1191 (u1191 z) :=
  Interval.add (Block009.row_sound (39 : Fin 128)) (range1188 z hz) (range1190 z hz)

theorem range1192 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1192 (u1192 z) :=
  Interval.add (Block009.row_sound (40 : Fin 128)) (range189 z hz) (range1111 z hz)

theorem range1193 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1193 (u1193 z) :=
  Interval.add (Block009.row_sound (41 : Fin 128)) (range201 z hz) (range1177 z hz)

theorem range1194 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1194 (u1194 z) :=
  Interval.mul (Block009.row_sound (42 : Fin 128)) (range1185 z hz) (range1193 z hz)

theorem range1195 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1195 (u1195 z) :=
  Interval.mul (Block009.row_sound (43 : Fin 128)) (range1186 z hz) (range1192 z hz)

theorem range1196 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1196 (u1196 z) :=
  Interval.neg (Block009.row_sound (44 : Fin 128)) (range1195 z hz)

theorem range1197 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1197 (u1197 z) :=
  Interval.add (Block009.row_sound (45 : Fin 128)) (range1194 z hz) (range1196 z hz)

theorem range1198 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1198 (u1198 z) :=
  Interval.add (Block009.row_sound (46 : Fin 128)) (range189 z hz) (range1021 z hz)

theorem range1199 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1199 (u1199 z) :=
  Interval.add (Block009.row_sound (47 : Fin 128)) (range201 z hz) (range1023 z hz)

theorem range1200 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1200 (u1200 z) :=
  Interval.mul (Block009.row_sound (48 : Fin 128)) (range1087 z hz) (range1199 z hz)

theorem range1201 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1201 (u1201 z) :=
  Interval.mul (Block009.row_sound (49 : Fin 128)) (range1102 z hz) (range1198 z hz)

theorem range1202 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1202 (u1202 z) :=
  Interval.neg (Block009.row_sound (50 : Fin 128)) (range1201 z hz)

theorem range1203 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1203 (u1203 z) :=
  Interval.add (Block009.row_sound (51 : Fin 128)) (range1200 z hz) (range1202 z hz)

theorem range1204 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1204 (u1204 z) :=
  Interval.add (Block009.row_sound (52 : Fin 128)) (range201 z hz) (range1113 z hz)

theorem range1205 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1205 (u1205 z) :=
  Interval.mul (Block009.row_sound (53 : Fin 128)) (range1115 z hz) (range1204 z hz)

theorem range1206 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1206 (u1206 z) :=
  Interval.mul (Block009.row_sound (54 : Fin 128)) (range1116 z hz) (range1192 z hz)

theorem range1207 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1207 (u1207 z) :=
  Interval.neg (Block009.row_sound (55 : Fin 128)) (range1206 z hz)

theorem range1208 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1208 (u1208 z) :=
  Interval.add (Block009.row_sound (56 : Fin 128)) (range1205 z hz) (range1207 z hz)

theorem range1209 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1209 (u1209 z) :=
  Interval.mul (Block009.row_sound (57 : Fin 128)) (range1121 z hz) (range1204 z hz)

theorem range1210 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1210 (u1210 z) :=
  Interval.mul (Block009.row_sound (58 : Fin 128)) (range1122 z hz) (range1192 z hz)

theorem range1211 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1211 (u1211 z) :=
  Interval.neg (Block009.row_sound (59 : Fin 128)) (range1210 z hz)

theorem range1212 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1212 (u1212 z) :=
  Interval.add (Block009.row_sound (60 : Fin 128)) (range1209 z hz) (range1211 z hz)

theorem range1213 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1213 (u1213 z) :=
  Interval.add (Block009.row_sound (61 : Fin 128)) (range189 z hz) (range1131 z hz)

theorem range1214 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1214 (u1214 z) :=
  Interval.add (Block009.row_sound (62 : Fin 128)) (range201 z hz) (range1133 z hz)

theorem range1215 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1215 (u1215 z) :=
  Interval.mul (Block009.row_sound (63 : Fin 128)) (range1135 z hz) (range1214 z hz)

theorem range1216 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1216 (u1216 z) :=
  Interval.mul (Block009.row_sound (64 : Fin 128)) (range1136 z hz) (range1213 z hz)

theorem range1217 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1217 (u1217 z) :=
  Interval.neg (Block009.row_sound (65 : Fin 128)) (range1216 z hz)

theorem range1218 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1218 (u1218 z) :=
  Interval.add (Block009.row_sound (66 : Fin 128)) (range1215 z hz) (range1217 z hz)

theorem range1219 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1219 (u1219 z) :=
  Interval.mul (Block009.row_sound (67 : Fin 128)) (range1141 z hz) (range1214 z hz)

theorem range1220 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1220 (u1220 z) :=
  Interval.mul (Block009.row_sound (68 : Fin 128)) (range1142 z hz) (range1213 z hz)

theorem range1221 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1221 (u1221 z) :=
  Interval.neg (Block009.row_sound (69 : Fin 128)) (range1220 z hz)

theorem range1222 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1222 (u1222 z) :=
  Interval.add (Block009.row_sound (70 : Fin 128)) (range1219 z hz) (range1221 z hz)

theorem range1223 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1223 (u1223 z) :=
  Interval.add (Block009.row_sound (71 : Fin 128)) (range189 z hz) (range1151 z hz)

theorem range1224 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1224 (u1224 z) :=
  Interval.add (Block009.row_sound (72 : Fin 128)) (range201 z hz) (range1153 z hz)

theorem range1225 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1225 (u1225 z) :=
  Interval.mul (Block009.row_sound (73 : Fin 128)) (range1155 z hz) (range1224 z hz)

theorem range1226 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1226 (u1226 z) :=
  Interval.mul (Block009.row_sound (74 : Fin 128)) (range1156 z hz) (range1223 z hz)

theorem range1227 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1227 (u1227 z) :=
  Interval.neg (Block009.row_sound (75 : Fin 128)) (range1226 z hz)

theorem range1228 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1228 (u1228 z) :=
  Interval.add (Block009.row_sound (76 : Fin 128)) (range1225 z hz) (range1227 z hz)

theorem range1229 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1229 (u1229 z) :=
  Interval.mul (Block009.row_sound (77 : Fin 128)) (range1152 z hz) (range1224 z hz)

theorem range1230 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1230 (u1230 z) :=
  Interval.mul (Block009.row_sound (78 : Fin 128)) (range1154 z hz) (range1223 z hz)

theorem range1231 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1231 (u1231 z) :=
  Interval.neg (Block009.row_sound (79 : Fin 128)) (range1230 z hz)

theorem range1232 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1232 (u1232 z) :=
  Interval.add (Block009.row_sound (80 : Fin 128)) (range1229 z hz) (range1231 z hz)

theorem range1233 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1233 (u1233 z) :=
  Interval.neg (Block009.row_sound (81 : Fin 128)) (range235 z hz)

theorem range1234 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1234 (u1234 z) :=
  Interval.add (Block009.row_sound (82 : Fin 128)) (range258 z hz) (range1233 z hz)

theorem range1235 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1235 (u1235 z) :=
  Interval.neg (Block009.row_sound (83 : Fin 128)) (range238 z hz)

theorem range1236 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1236 (u1236 z) :=
  Interval.add (Block009.row_sound (84 : Fin 128)) (range262 z hz) (range1235 z hz)

theorem range1237 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1237 (u1237 z) :=
  Interval.add (Block009.row_sound (85 : Fin 128)) (range189 z hz) (range1233 z hz)

theorem range1238 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1238 (u1238 z) :=
  Interval.add (Block009.row_sound (86 : Fin 128)) (range201 z hz) (range1235 z hz)

theorem range1239 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1239 (u1239 z) :=
  Interval.mul (Block009.row_sound (87 : Fin 128)) (range1234 z hz) (range1238 z hz)

theorem range1240 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1240 (u1240 z) :=
  Interval.mul (Block009.row_sound (88 : Fin 128)) (range1236 z hz) (range1237 z hz)

theorem range1241 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1241 (u1241 z) :=
  Interval.neg (Block009.row_sound (89 : Fin 128)) (range1240 z hz)

theorem range1242 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1242 (u1242 z) :=
  Interval.add (Block009.row_sound (90 : Fin 128)) (range1239 z hz) (range1241 z hz)

theorem range1243 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1243 (u1243 z) :=
  Interval.add (Block009.row_sound (91 : Fin 128)) (range242 z hz) (range1233 z hz)

theorem range1244 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1244 (u1244 z) :=
  Interval.add (Block009.row_sound (92 : Fin 128)) (range246 z hz) (range1235 z hz)

theorem range1245 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1245 (u1245 z) :=
  Interval.mul (Block009.row_sound (93 : Fin 128)) (range1243 z hz) (range1236 z hz)

theorem range1246 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1246 (u1246 z) :=
  Interval.mul (Block009.row_sound (94 : Fin 128)) (range1244 z hz) (range1234 z hz)

theorem range1247 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1247 (u1247 z) :=
  Interval.neg (Block009.row_sound (95 : Fin 128)) (range1246 z hz)

theorem range1248 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1248 (u1248 z) :=
  Interval.add (Block009.row_sound (96 : Fin 128)) (range1245 z hz) (range1247 z hz)

theorem range1249 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1249 (u1249 z) :=
  Interval.mul (Block009.row_sound (97 : Fin 128)) (range1243 z hz) (range1238 z hz)

theorem range1250 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1250 (u1250 z) :=
  Interval.mul (Block009.row_sound (98 : Fin 128)) (range1244 z hz) (range1237 z hz)

theorem range1251 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1251 (u1251 z) :=
  Interval.neg (Block009.row_sound (99 : Fin 128)) (range1250 z hz)

theorem range1252 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1252 (u1252 z) :=
  Interval.add (Block009.row_sound (100 : Fin 128)) (range1249 z hz) (range1251 z hz)

theorem range1253 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1253 (u1253 z) :=
  Interval.neg (Block009.row_sound (101 : Fin 128)) (range246 z hz)

theorem range1254 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1254 (u1254 z) :=
  Interval.add (Block009.row_sound (102 : Fin 128)) (range262 z hz) (range1253 z hz)

theorem range1255 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1255 (u1255 z) :=
  Interval.add (Block009.row_sound (103 : Fin 128)) (range201 z hz) (range1253 z hz)

theorem range1256 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1256 (u1256 z) :=
  Interval.mul (Block009.row_sound (104 : Fin 128)) (range1155 z hz) (range1255 z hz)

theorem range1257 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1257 (u1257 z) :=
  Interval.mul (Block009.row_sound (105 : Fin 128)) (range1254 z hz) (range1223 z hz)

theorem range1258 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1258 (u1258 z) :=
  Interval.neg (Block009.row_sound (106 : Fin 128)) (range1257 z hz)

theorem range1259 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1259 (u1259 z) :=
  Interval.add (Block009.row_sound (107 : Fin 128)) (range1256 z hz) (range1258 z hz)

theorem range1260 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1260 (u1260 z) :=
  Interval.add (Block009.row_sound (108 : Fin 128)) (range270 z hz) (range1177 z hz)

theorem range1261 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1261 (u1261 z) :=
  Interval.mul (Block009.row_sound (109 : Fin 128)) (range1185 z hz) (range1186 z hz)

theorem range1262 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1262 (u1262 z) :=
  Interval.mul (Block009.row_sound (110 : Fin 128)) (range1260 z hz) (range1185 z hz)

theorem range1263 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1263 (u1263 z) :=
  Interval.neg (Block009.row_sound (111 : Fin 128)) (range1262 z hz)

theorem range1264 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1264 (u1264 z) :=
  Interval.add (Block009.row_sound (112 : Fin 128)) (range1261 z hz) (range1263 z hz)

theorem range1265 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1265 (u1265 z) :=
  Interval.mul (Block009.row_sound (113 : Fin 128)) (range1260 z hz) (range1192 z hz)

theorem range1266 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1266 (u1266 z) :=
  Interval.neg (Block009.row_sound (114 : Fin 128)) (range1265 z hz)

theorem range1267 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1267 (u1267 z) :=
  Interval.add (Block009.row_sound (115 : Fin 128)) (range1194 z hz) (range1266 z hz)

theorem range1268 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1268 (u1268 z) :=
  Interval.add (Block009.row_sound (116 : Fin 128)) (range201 z hz) (range1080 z hz)

theorem range1269 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1269 (u1269 z) :=
  Interval.mul (Block009.row_sound (117 : Fin 128)) (range1074 z hz) (range1268 z hz)

theorem range1270 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1270 (u1270 z) :=
  Interval.mul (Block009.row_sound (118 : Fin 128)) (range1081 z hz) (range1198 z hz)

theorem range1271 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1271 (u1271 z) :=
  Interval.neg (Block009.row_sound (119 : Fin 128)) (range1270 z hz)

theorem range1272 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1272 (u1272 z) :=
  Interval.add (Block009.row_sound (120 : Fin 128)) (range1269 z hz) (range1271 z hz)

theorem range1273 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1273 (u1273 z) :=
  Interval.add (Block009.row_sound (121 : Fin 128)) (range276 z hz) (range1080 z hz)

theorem range1274 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1274 (u1274 z) :=
  Interval.mul (Block009.row_sound (122 : Fin 128)) (range1049 z hz) (range1081 z hz)

theorem range1275 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1275 (u1275 z) :=
  Interval.mul (Block009.row_sound (123 : Fin 128)) (range1273 z hz) (range1074 z hz)

theorem range1276 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1276 (u1276 z) :=
  Interval.neg (Block009.row_sound (124 : Fin 128)) (range1275 z hz)

theorem range1277 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1277 (u1277 z) :=
  Interval.add (Block009.row_sound (125 : Fin 128)) (range1274 z hz) (range1276 z hz)

theorem range1278 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1278 (u1278 z) :=
  Interval.mul (Block009.row_sound (126 : Fin 128)) (range1049 z hz) (range1268 z hz)

theorem range1279 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1279 (u1279 z) :=
  Interval.mul (Block009.row_sound (127 : Fin 128)) (range1273 z hz) (range1198 z hz)

end DiskCovering.N27.Upper.Circuit
