module

public import DiskCovering.N27.Upper.Ranges.Block000
meta import DiskCovering.N27.Upper.Ranges.Block000
public import DiskCovering.N27.Upper.RangeData.Block001
meta import DiskCovering.N27.Upper.RangeData.Block001

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block001

def rows : Array IntervalCheckRow.Row := #[
  .add b126 b127 b128,
  .mul b100 b79 b129,
  .add b91 b129 b130,
  .mul b103 b85 b131,
  .add b130 b131 b132,
  .mul b106 b79 b133,
  .add b91 b133 b134,
  .mul b100 b85 b135,
  .add b134 b135 b136,
  .mul b111 b85 b137,
  .add b130 b137 b138,
  .add b130 b135 b139,
  .mul b115 b85 b140,
  .add b126 b140 b141,
  .mul b106 b85 b142,
  .add b134 b142 b143,
  .add b130 b142 b144,
  .mul b10 b86 b145,
  .add b91 b145 b146,
  .mul b91 b91 b147,
  .add b146 b147 b148,
  .mul b91 b86 b149,
  .add b91 b149 b150,
  .mul b10 b91 b151,
  .add b150 b151 b152,
  .mul b100 b86 b153,
  .add b91 b153 b154,
  .mul b103 b91 b155,
  .add b154 b155 b156,
  .mul b106 b86 b157,
  .add b91 b157 b158,
  .mul b100 b91 b159,
  .add b158 b159 b160,
  .mul b111 b91 b161,
  .add b154 b161 b162,
  .add b154 b159 b163,
  .mul b10 b87 b164,
  .add b91 b164 b165,
  .add b165 b147 b166,
  .mul b91 b87 b167,
  .add b91 b167 b168,
  .add b168 b151 b169,
  .mul b100 b87 b170,
  .add b91 b170 b171,
  .add b171 b155 b172,
  .mul b106 b87 b173,
  .add b91 b173 b174,
  .add b174 b159 b175,
  .add b171 b161 b176,
  .add b171 b159 b177,
  .mul b10 b88 b178,
  .add b91 b178 b179,
  .mul b91 b89 b180,
  .add b179 b180 b181,
  .mul b91 b88 b182,
  .add b91 b182 b183,
  .mul b10 b89 b184,
  .add b183 b184 b185,
  .mul b100 b88 b186,
  .add b91 b186 b187,
  .mul b103 b89 b188,
  .add b187 b188 b189,
  .mul b106 b88 b190,
  .add b91 b190 b191,
  .mul b100 b89 b192,
  .add b191 b192 b193,
  .mul b111 b89 b194,
  .add b187 b194 b195,
  .add b187 b192 b196,
  .mul b115 b89 b197,
  .add b183 b197 b198,
  .mul b106 b89 b199,
  .add b191 b199 b200,
  .add b187 b199 b201,
  .mul b10 b90 b202,
  .add b91 b202 b203,
  .add b203 b147 b204,
  .mul b91 b90 b205,
  .add b91 b205 b206,
  .add b206 b151 b207,
  .mul b100 b90 b208,
  .add b91 b208 b209,
  .add b209 b155 b210,
  .mul b106 b90 b211,
  .add b91 b211 b212,
  .add b212 b159 b213,
  .add b209 b161 b214,
  .add b209 b159 b215,
  .mul b71 b79 b216,
  .mul b12 b80 b217,
  .mul b217 b85 b218,
  .add b216 b218 b219,
  .mul b16 b219 b220,
  .mul b79 b79 b221,
  .mul b12 b85 b222,
  .mul b222 b85 b223,
  .add b221 b223 b224,
  .inv b224 b225,
  .mul b220 b225 b226,
  .mul b226 b79 b227,
  .neg b71 b228,
  .add b227 b228 b229,
  .mul b226 b85 b230,
  .neg b80 b231,
  .add b230 b231 b232,
  .mul b10 b10 b233,
  .add b91 b233 b234,
  .add b234 b147 b235,
  .mul b91 b10 b236,
  .add b91 b236 b237,
  .add b237 b151 b238,
  .mul b10 b71 b239,
  .add b91 b239 b240,
  .mul b91 b73 b241,
  .add b240 b241 b242,
  .mul b91 b71 b243,
  .add b91 b243 b244,
  .mul b115 b73 b245,
  .add b244 b245 b246,
  .mul b10 b229 b247,
  .add b91 b247 b248,
  .mul b91 b232 b249,
  .add b248 b249 b250,
  .mul b91 b229 b251,
  .add b91 b251 b252,
  .mul b10 b232 b253,
  .add b252 b253 b254,
  .mul b100 b229 b255]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block001

theorem range128 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b128 (u128 z) :=
  Interval.add (Block001.row_sound (0 : Fin 128)) (range126 z hz) (range127 z hz)

theorem range129 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b129 (u129 z) :=
  Interval.mul (Block001.row_sound (1 : Fin 128)) (range100 z hz) (range79 z hz)

theorem range130 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b130 (u130 z) :=
  Interval.add (Block001.row_sound (2 : Fin 128)) (range91 z hz) (range129 z hz)

theorem range131 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b131 (u131 z) :=
  Interval.mul (Block001.row_sound (3 : Fin 128)) (range103 z hz) (range85 z hz)

theorem range132 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b132 (u132 z) :=
  Interval.add (Block001.row_sound (4 : Fin 128)) (range130 z hz) (range131 z hz)

theorem range133 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b133 (u133 z) :=
  Interval.mul (Block001.row_sound (5 : Fin 128)) (range106 z hz) (range79 z hz)

theorem range134 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b134 (u134 z) :=
  Interval.add (Block001.row_sound (6 : Fin 128)) (range91 z hz) (range133 z hz)

theorem range135 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b135 (u135 z) :=
  Interval.mul (Block001.row_sound (7 : Fin 128)) (range100 z hz) (range85 z hz)

theorem range136 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b136 (u136 z) :=
  Interval.add (Block001.row_sound (8 : Fin 128)) (range134 z hz) (range135 z hz)

theorem range137 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b137 (u137 z) :=
  Interval.mul (Block001.row_sound (9 : Fin 128)) (range111 z hz) (range85 z hz)

theorem range138 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b138 (u138 z) :=
  Interval.add (Block001.row_sound (10 : Fin 128)) (range130 z hz) (range137 z hz)

theorem range139 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b139 (u139 z) :=
  Interval.add (Block001.row_sound (11 : Fin 128)) (range130 z hz) (range135 z hz)

theorem range140 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b140 (u140 z) :=
  Interval.mul (Block001.row_sound (12 : Fin 128)) (range115 z hz) (range85 z hz)

theorem range141 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b141 (u141 z) :=
  Interval.add (Block001.row_sound (13 : Fin 128)) (range126 z hz) (range140 z hz)

theorem range142 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b142 (u142 z) :=
  Interval.mul (Block001.row_sound (14 : Fin 128)) (range106 z hz) (range85 z hz)

theorem range143 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b143 (u143 z) :=
  Interval.add (Block001.row_sound (15 : Fin 128)) (range134 z hz) (range142 z hz)

theorem range144 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b144 (u144 z) :=
  Interval.add (Block001.row_sound (16 : Fin 128)) (range130 z hz) (range142 z hz)

theorem range145 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b145 (u145 z) :=
  Interval.mul (Block001.row_sound (17 : Fin 128)) (range10 z hz) (range86 z hz)

theorem range146 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b146 (u146 z) :=
  Interval.add (Block001.row_sound (18 : Fin 128)) (range91 z hz) (range145 z hz)

theorem range147 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b147 (u147 z) :=
  Interval.mul (Block001.row_sound (19 : Fin 128)) (range91 z hz) (range91 z hz)

theorem range148 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b148 (u148 z) :=
  Interval.add (Block001.row_sound (20 : Fin 128)) (range146 z hz) (range147 z hz)

theorem range149 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b149 (u149 z) :=
  Interval.mul (Block001.row_sound (21 : Fin 128)) (range91 z hz) (range86 z hz)

theorem range150 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b150 (u150 z) :=
  Interval.add (Block001.row_sound (22 : Fin 128)) (range91 z hz) (range149 z hz)

theorem range151 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b151 (u151 z) :=
  Interval.mul (Block001.row_sound (23 : Fin 128)) (range10 z hz) (range91 z hz)

theorem range152 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b152 (u152 z) :=
  Interval.add (Block001.row_sound (24 : Fin 128)) (range150 z hz) (range151 z hz)

theorem range153 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b153 (u153 z) :=
  Interval.mul (Block001.row_sound (25 : Fin 128)) (range100 z hz) (range86 z hz)

theorem range154 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b154 (u154 z) :=
  Interval.add (Block001.row_sound (26 : Fin 128)) (range91 z hz) (range153 z hz)

theorem range155 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b155 (u155 z) :=
  Interval.mul (Block001.row_sound (27 : Fin 128)) (range103 z hz) (range91 z hz)

theorem range156 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b156 (u156 z) :=
  Interval.add (Block001.row_sound (28 : Fin 128)) (range154 z hz) (range155 z hz)

theorem range157 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b157 (u157 z) :=
  Interval.mul (Block001.row_sound (29 : Fin 128)) (range106 z hz) (range86 z hz)

theorem range158 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b158 (u158 z) :=
  Interval.add (Block001.row_sound (30 : Fin 128)) (range91 z hz) (range157 z hz)

theorem range159 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b159 (u159 z) :=
  Interval.mul (Block001.row_sound (31 : Fin 128)) (range100 z hz) (range91 z hz)

theorem range160 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b160 (u160 z) :=
  Interval.add (Block001.row_sound (32 : Fin 128)) (range158 z hz) (range159 z hz)

theorem range161 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b161 (u161 z) :=
  Interval.mul (Block001.row_sound (33 : Fin 128)) (range111 z hz) (range91 z hz)

theorem range162 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b162 (u162 z) :=
  Interval.add (Block001.row_sound (34 : Fin 128)) (range154 z hz) (range161 z hz)

theorem range163 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b163 (u163 z) :=
  Interval.add (Block001.row_sound (35 : Fin 128)) (range154 z hz) (range159 z hz)

theorem range164 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b164 (u164 z) :=
  Interval.mul (Block001.row_sound (36 : Fin 128)) (range10 z hz) (range87 z hz)

theorem range165 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b165 (u165 z) :=
  Interval.add (Block001.row_sound (37 : Fin 128)) (range91 z hz) (range164 z hz)

theorem range166 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b166 (u166 z) :=
  Interval.add (Block001.row_sound (38 : Fin 128)) (range165 z hz) (range147 z hz)

theorem range167 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b167 (u167 z) :=
  Interval.mul (Block001.row_sound (39 : Fin 128)) (range91 z hz) (range87 z hz)

theorem range168 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b168 (u168 z) :=
  Interval.add (Block001.row_sound (40 : Fin 128)) (range91 z hz) (range167 z hz)

theorem range169 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b169 (u169 z) :=
  Interval.add (Block001.row_sound (41 : Fin 128)) (range168 z hz) (range151 z hz)

theorem range170 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b170 (u170 z) :=
  Interval.mul (Block001.row_sound (42 : Fin 128)) (range100 z hz) (range87 z hz)

theorem range171 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b171 (u171 z) :=
  Interval.add (Block001.row_sound (43 : Fin 128)) (range91 z hz) (range170 z hz)

theorem range172 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b172 (u172 z) :=
  Interval.add (Block001.row_sound (44 : Fin 128)) (range171 z hz) (range155 z hz)

theorem range173 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b173 (u173 z) :=
  Interval.mul (Block001.row_sound (45 : Fin 128)) (range106 z hz) (range87 z hz)

theorem range174 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b174 (u174 z) :=
  Interval.add (Block001.row_sound (46 : Fin 128)) (range91 z hz) (range173 z hz)

theorem range175 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b175 (u175 z) :=
  Interval.add (Block001.row_sound (47 : Fin 128)) (range174 z hz) (range159 z hz)

theorem range176 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b176 (u176 z) :=
  Interval.add (Block001.row_sound (48 : Fin 128)) (range171 z hz) (range161 z hz)

theorem range177 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b177 (u177 z) :=
  Interval.add (Block001.row_sound (49 : Fin 128)) (range171 z hz) (range159 z hz)

theorem range178 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b178 (u178 z) :=
  Interval.mul (Block001.row_sound (50 : Fin 128)) (range10 z hz) (range88 z hz)

theorem range179 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b179 (u179 z) :=
  Interval.add (Block001.row_sound (51 : Fin 128)) (range91 z hz) (range178 z hz)

theorem range180 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b180 (u180 z) :=
  Interval.mul (Block001.row_sound (52 : Fin 128)) (range91 z hz) (range89 z hz)

theorem range181 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b181 (u181 z) :=
  Interval.add (Block001.row_sound (53 : Fin 128)) (range179 z hz) (range180 z hz)

theorem range182 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b182 (u182 z) :=
  Interval.mul (Block001.row_sound (54 : Fin 128)) (range91 z hz) (range88 z hz)

theorem range183 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b183 (u183 z) :=
  Interval.add (Block001.row_sound (55 : Fin 128)) (range91 z hz) (range182 z hz)

theorem range184 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b184 (u184 z) :=
  Interval.mul (Block001.row_sound (56 : Fin 128)) (range10 z hz) (range89 z hz)

theorem range185 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b185 (u185 z) :=
  Interval.add (Block001.row_sound (57 : Fin 128)) (range183 z hz) (range184 z hz)

theorem range186 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b186 (u186 z) :=
  Interval.mul (Block001.row_sound (58 : Fin 128)) (range100 z hz) (range88 z hz)

theorem range187 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b187 (u187 z) :=
  Interval.add (Block001.row_sound (59 : Fin 128)) (range91 z hz) (range186 z hz)

theorem range188 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b188 (u188 z) :=
  Interval.mul (Block001.row_sound (60 : Fin 128)) (range103 z hz) (range89 z hz)

theorem range189 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b189 (u189 z) :=
  Interval.add (Block001.row_sound (61 : Fin 128)) (range187 z hz) (range188 z hz)

theorem range190 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b190 (u190 z) :=
  Interval.mul (Block001.row_sound (62 : Fin 128)) (range106 z hz) (range88 z hz)

theorem range191 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b191 (u191 z) :=
  Interval.add (Block001.row_sound (63 : Fin 128)) (range91 z hz) (range190 z hz)

theorem range192 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b192 (u192 z) :=
  Interval.mul (Block001.row_sound (64 : Fin 128)) (range100 z hz) (range89 z hz)

theorem range193 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b193 (u193 z) :=
  Interval.add (Block001.row_sound (65 : Fin 128)) (range191 z hz) (range192 z hz)

theorem range194 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b194 (u194 z) :=
  Interval.mul (Block001.row_sound (66 : Fin 128)) (range111 z hz) (range89 z hz)

theorem range195 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b195 (u195 z) :=
  Interval.add (Block001.row_sound (67 : Fin 128)) (range187 z hz) (range194 z hz)

theorem range196 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b196 (u196 z) :=
  Interval.add (Block001.row_sound (68 : Fin 128)) (range187 z hz) (range192 z hz)

theorem range197 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b197 (u197 z) :=
  Interval.mul (Block001.row_sound (69 : Fin 128)) (range115 z hz) (range89 z hz)

theorem range198 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b198 (u198 z) :=
  Interval.add (Block001.row_sound (70 : Fin 128)) (range183 z hz) (range197 z hz)

theorem range199 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b199 (u199 z) :=
  Interval.mul (Block001.row_sound (71 : Fin 128)) (range106 z hz) (range89 z hz)

theorem range200 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b200 (u200 z) :=
  Interval.add (Block001.row_sound (72 : Fin 128)) (range191 z hz) (range199 z hz)

theorem range201 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b201 (u201 z) :=
  Interval.add (Block001.row_sound (73 : Fin 128)) (range187 z hz) (range199 z hz)

theorem range202 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b202 (u202 z) :=
  Interval.mul (Block001.row_sound (74 : Fin 128)) (range10 z hz) (range90 z hz)

theorem range203 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b203 (u203 z) :=
  Interval.add (Block001.row_sound (75 : Fin 128)) (range91 z hz) (range202 z hz)

theorem range204 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b204 (u204 z) :=
  Interval.add (Block001.row_sound (76 : Fin 128)) (range203 z hz) (range147 z hz)

theorem range205 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b205 (u205 z) :=
  Interval.mul (Block001.row_sound (77 : Fin 128)) (range91 z hz) (range90 z hz)

theorem range206 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b206 (u206 z) :=
  Interval.add (Block001.row_sound (78 : Fin 128)) (range91 z hz) (range205 z hz)

theorem range207 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b207 (u207 z) :=
  Interval.add (Block001.row_sound (79 : Fin 128)) (range206 z hz) (range151 z hz)

theorem range208 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b208 (u208 z) :=
  Interval.mul (Block001.row_sound (80 : Fin 128)) (range100 z hz) (range90 z hz)

theorem range209 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b209 (u209 z) :=
  Interval.add (Block001.row_sound (81 : Fin 128)) (range91 z hz) (range208 z hz)

theorem range210 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b210 (u210 z) :=
  Interval.add (Block001.row_sound (82 : Fin 128)) (range209 z hz) (range155 z hz)

theorem range211 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b211 (u211 z) :=
  Interval.mul (Block001.row_sound (83 : Fin 128)) (range106 z hz) (range90 z hz)

theorem range212 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b212 (u212 z) :=
  Interval.add (Block001.row_sound (84 : Fin 128)) (range91 z hz) (range211 z hz)

theorem range213 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b213 (u213 z) :=
  Interval.add (Block001.row_sound (85 : Fin 128)) (range212 z hz) (range159 z hz)

theorem range214 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b214 (u214 z) :=
  Interval.add (Block001.row_sound (86 : Fin 128)) (range209 z hz) (range161 z hz)

theorem range215 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b215 (u215 z) :=
  Interval.add (Block001.row_sound (87 : Fin 128)) (range209 z hz) (range159 z hz)

theorem range216 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b216 (u216 z) :=
  Interval.mul (Block001.row_sound (88 : Fin 128)) (range71 z hz) (range79 z hz)

theorem range217 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b217 (u217 z) :=
  Interval.mul (Block001.row_sound (89 : Fin 128)) (range12 z hz) (range80 z hz)

theorem range218 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b218 (u218 z) :=
  Interval.mul (Block001.row_sound (90 : Fin 128)) (range217 z hz) (range85 z hz)

theorem range219 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b219 (u219 z) :=
  Interval.add (Block001.row_sound (91 : Fin 128)) (range216 z hz) (range218 z hz)

theorem range220 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b220 (u220 z) :=
  Interval.mul (Block001.row_sound (92 : Fin 128)) (range16 z hz) (range219 z hz)

theorem range221 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b221 (u221 z) :=
  Interval.mul (Block001.row_sound (93 : Fin 128)) (range79 z hz) (range79 z hz)

theorem range222 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b222 (u222 z) :=
  Interval.mul (Block001.row_sound (94 : Fin 128)) (range12 z hz) (range85 z hz)

theorem range223 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b223 (u223 z) :=
  Interval.mul (Block001.row_sound (95 : Fin 128)) (range222 z hz) (range85 z hz)

theorem range224 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b224 (u224 z) :=
  Interval.add (Block001.row_sound (96 : Fin 128)) (range221 z hz) (range223 z hz)

theorem range225 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b225 (u225 z) :=
  Interval.inv (Block001.row_sound (97 : Fin 128)) (range224 z hz)

theorem range226 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b226 (u226 z) :=
  Interval.mul (Block001.row_sound (98 : Fin 128)) (range220 z hz) (range225 z hz)

theorem range227 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b227 (u227 z) :=
  Interval.mul (Block001.row_sound (99 : Fin 128)) (range226 z hz) (range79 z hz)

theorem range228 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b228 (u228 z) :=
  Interval.neg (Block001.row_sound (100 : Fin 128)) (range71 z hz)

theorem range229 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b229 (u229 z) :=
  Interval.add (Block001.row_sound (101 : Fin 128)) (range227 z hz) (range228 z hz)

theorem range230 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b230 (u230 z) :=
  Interval.mul (Block001.row_sound (102 : Fin 128)) (range226 z hz) (range85 z hz)

theorem range231 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b231 (u231 z) :=
  Interval.neg (Block001.row_sound (103 : Fin 128)) (range80 z hz)

theorem range232 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b232 (u232 z) :=
  Interval.add (Block001.row_sound (104 : Fin 128)) (range230 z hz) (range231 z hz)

theorem range233 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b233 (u233 z) :=
  Interval.mul (Block001.row_sound (105 : Fin 128)) (range10 z hz) (range10 z hz)

theorem range234 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b234 (u234 z) :=
  Interval.add (Block001.row_sound (106 : Fin 128)) (range91 z hz) (range233 z hz)

theorem range235 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b235 (u235 z) :=
  Interval.add (Block001.row_sound (107 : Fin 128)) (range234 z hz) (range147 z hz)

theorem range236 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b236 (u236 z) :=
  Interval.mul (Block001.row_sound (108 : Fin 128)) (range91 z hz) (range10 z hz)

theorem range237 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b237 (u237 z) :=
  Interval.add (Block001.row_sound (109 : Fin 128)) (range91 z hz) (range236 z hz)

theorem range238 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b238 (u238 z) :=
  Interval.add (Block001.row_sound (110 : Fin 128)) (range237 z hz) (range151 z hz)

theorem range239 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b239 (u239 z) :=
  Interval.mul (Block001.row_sound (111 : Fin 128)) (range10 z hz) (range71 z hz)

theorem range240 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b240 (u240 z) :=
  Interval.add (Block001.row_sound (112 : Fin 128)) (range91 z hz) (range239 z hz)

theorem range241 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b241 (u241 z) :=
  Interval.mul (Block001.row_sound (113 : Fin 128)) (range91 z hz) (range73 z hz)

theorem range242 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b242 (u242 z) :=
  Interval.add (Block001.row_sound (114 : Fin 128)) (range240 z hz) (range241 z hz)

theorem range243 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b243 (u243 z) :=
  Interval.mul (Block001.row_sound (115 : Fin 128)) (range91 z hz) (range71 z hz)

theorem range244 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b244 (u244 z) :=
  Interval.add (Block001.row_sound (116 : Fin 128)) (range91 z hz) (range243 z hz)

theorem range245 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b245 (u245 z) :=
  Interval.mul (Block001.row_sound (117 : Fin 128)) (range115 z hz) (range73 z hz)

theorem range246 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b246 (u246 z) :=
  Interval.add (Block001.row_sound (118 : Fin 128)) (range244 z hz) (range245 z hz)

theorem range247 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b247 (u247 z) :=
  Interval.mul (Block001.row_sound (119 : Fin 128)) (range10 z hz) (range229 z hz)

theorem range248 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b248 (u248 z) :=
  Interval.add (Block001.row_sound (120 : Fin 128)) (range91 z hz) (range247 z hz)

theorem range249 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b249 (u249 z) :=
  Interval.mul (Block001.row_sound (121 : Fin 128)) (range91 z hz) (range232 z hz)

theorem range250 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b250 (u250 z) :=
  Interval.add (Block001.row_sound (122 : Fin 128)) (range248 z hz) (range249 z hz)

theorem range251 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b251 (u251 z) :=
  Interval.mul (Block001.row_sound (123 : Fin 128)) (range91 z hz) (range229 z hz)

theorem range252 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b252 (u252 z) :=
  Interval.add (Block001.row_sound (124 : Fin 128)) (range91 z hz) (range251 z hz)

theorem range253 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b253 (u253 z) :=
  Interval.mul (Block001.row_sound (125 : Fin 128)) (range10 z hz) (range232 z hz)

theorem range254 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b254 (u254 z) :=
  Interval.add (Block001.row_sound (126 : Fin 128)) (range252 z hz) (range253 z hz)

theorem range255 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b255 (u255 z) :=
  Interval.mul (Block001.row_sound (127 : Fin 128)) (range100 z hz) (range229 z hz)

end DiskCovering.N27.Upper.Circuit
