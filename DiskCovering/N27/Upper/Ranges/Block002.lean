module

public import DiskCovering.N27.Upper.Ranges.Block001
meta import DiskCovering.N27.Upper.Ranges.Block001
public import DiskCovering.N27.Upper.RangeData.Block002
meta import DiskCovering.N27.Upper.RangeData.Block002

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block002

def rows : Array IntervalCheckRow.Row := #[
  .add b91 b255 b256,
  .mul b111 b232 b257,
  .add b256 b257 b258,
  .mul b106 b229 b259,
  .add b91 b259 b260,
  .mul b106 b232 b261,
  .add b260 b261 b262,
  .mul b100 b71 b263,
  .add b91 b263 b264,
  .mul b103 b73 b265,
  .add b264 b265 b266,
  .mul b106 b71 b267,
  .add b91 b267 b268,
  .mul b100 b73 b269,
  .add b268 b269 b270,
  .mul b100 b10 b271,
  .add b91 b271 b272,
  .add b272 b155 b273,
  .mul b106 b10 b274,
  .add b91 b274 b275,
  .add b275 b159 b276,
  .mul b111 b73 b277,
  .add b264 b277 b278,
  .mul b106 b73 b279,
  .add b268 b279 b280,
  .mul b103 b232 b281,
  .add b256 b281 b282,
  .mul b100 b232 b283,
  .add b260 b283 b284,
  .add b256 b261 b285,
  .add b264 b269 b286,
  .add b272 b161 b287,
  .add b272 b159 b288,
  .add b264 b279 b289,
  .add b256 b283 b290,
  .mul b115 b232 b291,
  .add b252 b291 b292,
  .mul b10 b73 b293,
  .add b244 b293 b294,
  .add b61 b88 b295,
  .mul b4 b59 b296,
  .neg b296 b297,
  .add b295 b297 b298,
  .add b62 b89 b299,
  .mul b4 b49 b300,
  .neg b300 b301,
  .add b299 b301 b302,
  .add b86 b4 b303,
  .neg b303 b304,
  .mul b304 b24 b305,
  .neg b4 b306,
  .add b90 b306 b307,
  .neg b87 b308,
  .add b4 b308 b309,
  .mul b309 b24 b310,
  .add b87 b306 b311,
  .mul b311 b24 b312,
  .neg b95 b313,
  .add b95 b313 b314,
  .neg b99 b315,
  .add b117 b315 b316,
  .add b204 b313 b317,
  .add b207 b315 b318,
  .mul b314 b318 b319,
  .mul b316 b317 b320,
  .neg b320 b321,
  .add b319 b321 b322,
  .mul b314 b314 b323,
  .mul b12 b316 b324,
  .mul b324 b316 b325,
  .add b323 b325 b326,
  .mul b326 b318 b327,
  .mul b317 b317 b328,
  .mul b12 b318 b329,
  .mul b329 b318 b330,
  .add b328 b330 b331,
  .mul b331 b316 b332,
  .neg b332 b333,
  .add b327 b333 b334,
  .mul b16 b322 b335,
  .inv b335 b336,
  .mul b334 b336 b337,
  .add b95 b337 b338,
  .mul b314 b331 b339,
  .mul b317 b326 b340,
  .neg b340 b341,
  .add b339 b341 b342,
  .subset ⟨6, 6⟩ b343,
  .mul b343 b322 b344,
  .inv b344 b345,
  .mul b342 b345 b346,
  .add b99 b346 b347,
  .mul b10 b298 b348,
  .add b91 b348 b349,
  .mul b91 b302 b350,
  .add b349 b350 b351,
  .mul b91 b298 b352,
  .add b91 b352 b353,
  .mul b10 b302 b354,
  .add b353 b354 b355,
  .mul b10 b296 b356,
  .add b91 b356 b357,
  .mul b91 b300 b358,
  .add b357 b358 b359,
  .mul b91 b296 b360,
  .add b91 b360 b361,
  .mul b10 b300 b362,
  .add b361 b362 b363,
  .mul b115 b302 b364,
  .add b353 b364 b365,
  .mul b115 b300 b366,
  .add b361 b366 b367,
  .neg b124 b368,
  .add b162 b368 b369,
  .neg b128 b370,
  .add b163 b370 b371,
  .add b181 b368 b372,
  .add b198 b370 b373,
  .mul b369 b373 b374,
  .mul b371 b372 b375,
  .neg b375 b376,
  .add b374 b376 b377,
  .mul b369 b369 b378,
  .mul b12 b371 b379,
  .mul b379 b371 b380,
  .add b378 b380 b381,
  .mul b381 b373 b382,
  .mul b372 b372 b383]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block002

theorem range256 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b256 (u256 z) :=
  Interval.add (Block002.row_sound (0 : Fin 128)) (range91 z hz) (range255 z hz)

theorem range257 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b257 (u257 z) :=
  Interval.mul (Block002.row_sound (1 : Fin 128)) (range111 z hz) (range232 z hz)

theorem range258 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b258 (u258 z) :=
  Interval.add (Block002.row_sound (2 : Fin 128)) (range256 z hz) (range257 z hz)

theorem range259 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b259 (u259 z) :=
  Interval.mul (Block002.row_sound (3 : Fin 128)) (range106 z hz) (range229 z hz)

theorem range260 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b260 (u260 z) :=
  Interval.add (Block002.row_sound (4 : Fin 128)) (range91 z hz) (range259 z hz)

theorem range261 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b261 (u261 z) :=
  Interval.mul (Block002.row_sound (5 : Fin 128)) (range106 z hz) (range232 z hz)

theorem range262 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b262 (u262 z) :=
  Interval.add (Block002.row_sound (6 : Fin 128)) (range260 z hz) (range261 z hz)

theorem range263 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b263 (u263 z) :=
  Interval.mul (Block002.row_sound (7 : Fin 128)) (range100 z hz) (range71 z hz)

theorem range264 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b264 (u264 z) :=
  Interval.add (Block002.row_sound (8 : Fin 128)) (range91 z hz) (range263 z hz)

theorem range265 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b265 (u265 z) :=
  Interval.mul (Block002.row_sound (9 : Fin 128)) (range103 z hz) (range73 z hz)

theorem range266 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b266 (u266 z) :=
  Interval.add (Block002.row_sound (10 : Fin 128)) (range264 z hz) (range265 z hz)

theorem range267 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b267 (u267 z) :=
  Interval.mul (Block002.row_sound (11 : Fin 128)) (range106 z hz) (range71 z hz)

theorem range268 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b268 (u268 z) :=
  Interval.add (Block002.row_sound (12 : Fin 128)) (range91 z hz) (range267 z hz)

theorem range269 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b269 (u269 z) :=
  Interval.mul (Block002.row_sound (13 : Fin 128)) (range100 z hz) (range73 z hz)

theorem range270 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b270 (u270 z) :=
  Interval.add (Block002.row_sound (14 : Fin 128)) (range268 z hz) (range269 z hz)

theorem range271 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b271 (u271 z) :=
  Interval.mul (Block002.row_sound (15 : Fin 128)) (range100 z hz) (range10 z hz)

theorem range272 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b272 (u272 z) :=
  Interval.add (Block002.row_sound (16 : Fin 128)) (range91 z hz) (range271 z hz)

theorem range273 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b273 (u273 z) :=
  Interval.add (Block002.row_sound (17 : Fin 128)) (range272 z hz) (range155 z hz)

theorem range274 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b274 (u274 z) :=
  Interval.mul (Block002.row_sound (18 : Fin 128)) (range106 z hz) (range10 z hz)

theorem range275 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b275 (u275 z) :=
  Interval.add (Block002.row_sound (19 : Fin 128)) (range91 z hz) (range274 z hz)

theorem range276 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b276 (u276 z) :=
  Interval.add (Block002.row_sound (20 : Fin 128)) (range275 z hz) (range159 z hz)

theorem range277 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b277 (u277 z) :=
  Interval.mul (Block002.row_sound (21 : Fin 128)) (range111 z hz) (range73 z hz)

theorem range278 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b278 (u278 z) :=
  Interval.add (Block002.row_sound (22 : Fin 128)) (range264 z hz) (range277 z hz)

theorem range279 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b279 (u279 z) :=
  Interval.mul (Block002.row_sound (23 : Fin 128)) (range106 z hz) (range73 z hz)

theorem range280 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b280 (u280 z) :=
  Interval.add (Block002.row_sound (24 : Fin 128)) (range268 z hz) (range279 z hz)

theorem range281 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b281 (u281 z) :=
  Interval.mul (Block002.row_sound (25 : Fin 128)) (range103 z hz) (range232 z hz)

theorem range282 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b282 (u282 z) :=
  Interval.add (Block002.row_sound (26 : Fin 128)) (range256 z hz) (range281 z hz)

theorem range283 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b283 (u283 z) :=
  Interval.mul (Block002.row_sound (27 : Fin 128)) (range100 z hz) (range232 z hz)

theorem range284 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b284 (u284 z) :=
  Interval.add (Block002.row_sound (28 : Fin 128)) (range260 z hz) (range283 z hz)

theorem range285 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b285 (u285 z) :=
  Interval.add (Block002.row_sound (29 : Fin 128)) (range256 z hz) (range261 z hz)

theorem range286 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b286 (u286 z) :=
  Interval.add (Block002.row_sound (30 : Fin 128)) (range264 z hz) (range269 z hz)

theorem range287 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b287 (u287 z) :=
  Interval.add (Block002.row_sound (31 : Fin 128)) (range272 z hz) (range161 z hz)

theorem range288 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b288 (u288 z) :=
  Interval.add (Block002.row_sound (32 : Fin 128)) (range272 z hz) (range159 z hz)

theorem range289 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b289 (u289 z) :=
  Interval.add (Block002.row_sound (33 : Fin 128)) (range264 z hz) (range279 z hz)

theorem range290 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b290 (u290 z) :=
  Interval.add (Block002.row_sound (34 : Fin 128)) (range256 z hz) (range283 z hz)

theorem range291 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b291 (u291 z) :=
  Interval.mul (Block002.row_sound (35 : Fin 128)) (range115 z hz) (range232 z hz)

theorem range292 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b292 (u292 z) :=
  Interval.add (Block002.row_sound (36 : Fin 128)) (range252 z hz) (range291 z hz)

theorem range293 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b293 (u293 z) :=
  Interval.mul (Block002.row_sound (37 : Fin 128)) (range10 z hz) (range73 z hz)

theorem range294 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b294 (u294 z) :=
  Interval.add (Block002.row_sound (38 : Fin 128)) (range244 z hz) (range293 z hz)

theorem range295 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b295 (u295 z) :=
  Interval.add (Block002.row_sound (39 : Fin 128)) (range61 z hz) (range88 z hz)

theorem range296 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b296 (u296 z) :=
  Interval.mul (Block002.row_sound (40 : Fin 128)) (range4 z hz) (range59 z hz)

theorem range297 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b297 (u297 z) :=
  Interval.neg (Block002.row_sound (41 : Fin 128)) (range296 z hz)

theorem range298 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b298 (u298 z) :=
  Interval.add (Block002.row_sound (42 : Fin 128)) (range295 z hz) (range297 z hz)

theorem range299 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b299 (u299 z) :=
  Interval.add (Block002.row_sound (43 : Fin 128)) (range62 z hz) (range89 z hz)

theorem range300 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b300 (u300 z) :=
  Interval.mul (Block002.row_sound (44 : Fin 128)) (range4 z hz) (range49 z hz)

theorem range301 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b301 (u301 z) :=
  Interval.neg (Block002.row_sound (45 : Fin 128)) (range300 z hz)

theorem range302 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b302 (u302 z) :=
  Interval.add (Block002.row_sound (46 : Fin 128)) (range299 z hz) (range301 z hz)

theorem range303 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b303 (u303 z) :=
  Interval.add (Block002.row_sound (47 : Fin 128)) (range86 z hz) (range4 z hz)

theorem range304 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b304 (u304 z) :=
  Interval.neg (Block002.row_sound (48 : Fin 128)) (range303 z hz)

theorem range305 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b305 (u305 z) :=
  Interval.mul (Block002.row_sound (49 : Fin 128)) (range304 z hz) (range24 z hz)

theorem range306 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b306 (u306 z) :=
  Interval.neg (Block002.row_sound (50 : Fin 128)) (range4 z hz)

theorem range307 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b307 (u307 z) :=
  Interval.add (Block002.row_sound (51 : Fin 128)) (range90 z hz) (range306 z hz)

theorem range308 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b308 (u308 z) :=
  Interval.neg (Block002.row_sound (52 : Fin 128)) (range87 z hz)

theorem range309 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b309 (u309 z) :=
  Interval.add (Block002.row_sound (53 : Fin 128)) (range4 z hz) (range308 z hz)

theorem range310 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b310 (u310 z) :=
  Interval.mul (Block002.row_sound (54 : Fin 128)) (range309 z hz) (range24 z hz)

theorem range311 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b311 (u311 z) :=
  Interval.add (Block002.row_sound (55 : Fin 128)) (range87 z hz) (range306 z hz)

theorem range312 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b312 (u312 z) :=
  Interval.mul (Block002.row_sound (56 : Fin 128)) (range311 z hz) (range24 z hz)

theorem range313 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b313 (u313 z) :=
  Interval.neg (Block002.row_sound (57 : Fin 128)) (range95 z hz)

theorem range314 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b314 (u314 z) :=
  Interval.add (Block002.row_sound (58 : Fin 128)) (range95 z hz) (range313 z hz)

theorem range315 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b315 (u315 z) :=
  Interval.neg (Block002.row_sound (59 : Fin 128)) (range99 z hz)

theorem range316 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b316 (u316 z) :=
  Interval.add (Block002.row_sound (60 : Fin 128)) (range117 z hz) (range315 z hz)

theorem range317 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b317 (u317 z) :=
  Interval.add (Block002.row_sound (61 : Fin 128)) (range204 z hz) (range313 z hz)

theorem range318 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b318 (u318 z) :=
  Interval.add (Block002.row_sound (62 : Fin 128)) (range207 z hz) (range315 z hz)

theorem range319 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b319 (u319 z) :=
  Interval.mul (Block002.row_sound (63 : Fin 128)) (range314 z hz) (range318 z hz)

theorem range320 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b320 (u320 z) :=
  Interval.mul (Block002.row_sound (64 : Fin 128)) (range316 z hz) (range317 z hz)

theorem range321 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b321 (u321 z) :=
  Interval.neg (Block002.row_sound (65 : Fin 128)) (range320 z hz)

theorem range322 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b322 (u322 z) :=
  Interval.add (Block002.row_sound (66 : Fin 128)) (range319 z hz) (range321 z hz)

theorem range323 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b323 (u323 z) :=
  Interval.mul (Block002.row_sound (67 : Fin 128)) (range314 z hz) (range314 z hz)

theorem range324 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b324 (u324 z) :=
  Interval.mul (Block002.row_sound (68 : Fin 128)) (range12 z hz) (range316 z hz)

theorem range325 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b325 (u325 z) :=
  Interval.mul (Block002.row_sound (69 : Fin 128)) (range324 z hz) (range316 z hz)

theorem range326 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b326 (u326 z) :=
  Interval.add (Block002.row_sound (70 : Fin 128)) (range323 z hz) (range325 z hz)

theorem range327 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b327 (u327 z) :=
  Interval.mul (Block002.row_sound (71 : Fin 128)) (range326 z hz) (range318 z hz)

theorem range328 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b328 (u328 z) :=
  Interval.mul (Block002.row_sound (72 : Fin 128)) (range317 z hz) (range317 z hz)

theorem range329 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b329 (u329 z) :=
  Interval.mul (Block002.row_sound (73 : Fin 128)) (range12 z hz) (range318 z hz)

theorem range330 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b330 (u330 z) :=
  Interval.mul (Block002.row_sound (74 : Fin 128)) (range329 z hz) (range318 z hz)

theorem range331 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b331 (u331 z) :=
  Interval.add (Block002.row_sound (75 : Fin 128)) (range328 z hz) (range330 z hz)

theorem range332 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b332 (u332 z) :=
  Interval.mul (Block002.row_sound (76 : Fin 128)) (range331 z hz) (range316 z hz)

theorem range333 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b333 (u333 z) :=
  Interval.neg (Block002.row_sound (77 : Fin 128)) (range332 z hz)

theorem range334 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b334 (u334 z) :=
  Interval.add (Block002.row_sound (78 : Fin 128)) (range327 z hz) (range333 z hz)

theorem range335 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b335 (u335 z) :=
  Interval.mul (Block002.row_sound (79 : Fin 128)) (range16 z hz) (range322 z hz)

theorem range336 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b336 (u336 z) :=
  Interval.inv (Block002.row_sound (80 : Fin 128)) (range335 z hz)

theorem range337 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b337 (u337 z) :=
  Interval.mul (Block002.row_sound (81 : Fin 128)) (range334 z hz) (range336 z hz)

theorem range338 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b338 (u338 z) :=
  Interval.add (Block002.row_sound (82 : Fin 128)) (range95 z hz) (range337 z hz)

theorem range339 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b339 (u339 z) :=
  Interval.mul (Block002.row_sound (83 : Fin 128)) (range314 z hz) (range331 z hz)

theorem range340 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b340 (u340 z) :=
  Interval.mul (Block002.row_sound (84 : Fin 128)) (range317 z hz) (range326 z hz)

theorem range341 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b341 (u341 z) :=
  Interval.neg (Block002.row_sound (85 : Fin 128)) (range340 z hz)

theorem range342 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b342 (u342 z) :=
  Interval.add (Block002.row_sound (86 : Fin 128)) (range339 z hz) (range341 z hz)

theorem range343 (z : Root.Vector) (_hz : Root.InBox z) :
    Interval.Contains b343 (u343 z) :=
  Interval.subset (Block002.row_sound (87 : Fin 128)) (Interval.constant (6))

theorem range344 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b344 (u344 z) :=
  Interval.mul (Block002.row_sound (88 : Fin 128)) (range343 z hz) (range322 z hz)

theorem range345 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b345 (u345 z) :=
  Interval.inv (Block002.row_sound (89 : Fin 128)) (range344 z hz)

theorem range346 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b346 (u346 z) :=
  Interval.mul (Block002.row_sound (90 : Fin 128)) (range342 z hz) (range345 z hz)

theorem range347 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b347 (u347 z) :=
  Interval.add (Block002.row_sound (91 : Fin 128)) (range99 z hz) (range346 z hz)

theorem range348 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b348 (u348 z) :=
  Interval.mul (Block002.row_sound (92 : Fin 128)) (range10 z hz) (range298 z hz)

theorem range349 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b349 (u349 z) :=
  Interval.add (Block002.row_sound (93 : Fin 128)) (range91 z hz) (range348 z hz)

theorem range350 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b350 (u350 z) :=
  Interval.mul (Block002.row_sound (94 : Fin 128)) (range91 z hz) (range302 z hz)

theorem range351 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b351 (u351 z) :=
  Interval.add (Block002.row_sound (95 : Fin 128)) (range349 z hz) (range350 z hz)

theorem range352 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b352 (u352 z) :=
  Interval.mul (Block002.row_sound (96 : Fin 128)) (range91 z hz) (range298 z hz)

theorem range353 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b353 (u353 z) :=
  Interval.add (Block002.row_sound (97 : Fin 128)) (range91 z hz) (range352 z hz)

theorem range354 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b354 (u354 z) :=
  Interval.mul (Block002.row_sound (98 : Fin 128)) (range10 z hz) (range302 z hz)

theorem range355 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b355 (u355 z) :=
  Interval.add (Block002.row_sound (99 : Fin 128)) (range353 z hz) (range354 z hz)

theorem range356 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b356 (u356 z) :=
  Interval.mul (Block002.row_sound (100 : Fin 128)) (range10 z hz) (range296 z hz)

theorem range357 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b357 (u357 z) :=
  Interval.add (Block002.row_sound (101 : Fin 128)) (range91 z hz) (range356 z hz)

theorem range358 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b358 (u358 z) :=
  Interval.mul (Block002.row_sound (102 : Fin 128)) (range91 z hz) (range300 z hz)

theorem range359 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b359 (u359 z) :=
  Interval.add (Block002.row_sound (103 : Fin 128)) (range357 z hz) (range358 z hz)

theorem range360 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b360 (u360 z) :=
  Interval.mul (Block002.row_sound (104 : Fin 128)) (range91 z hz) (range296 z hz)

theorem range361 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b361 (u361 z) :=
  Interval.add (Block002.row_sound (105 : Fin 128)) (range91 z hz) (range360 z hz)

theorem range362 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b362 (u362 z) :=
  Interval.mul (Block002.row_sound (106 : Fin 128)) (range10 z hz) (range300 z hz)

theorem range363 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b363 (u363 z) :=
  Interval.add (Block002.row_sound (107 : Fin 128)) (range361 z hz) (range362 z hz)

theorem range364 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b364 (u364 z) :=
  Interval.mul (Block002.row_sound (108 : Fin 128)) (range115 z hz) (range302 z hz)

theorem range365 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b365 (u365 z) :=
  Interval.add (Block002.row_sound (109 : Fin 128)) (range353 z hz) (range364 z hz)

theorem range366 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b366 (u366 z) :=
  Interval.mul (Block002.row_sound (110 : Fin 128)) (range115 z hz) (range300 z hz)

theorem range367 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b367 (u367 z) :=
  Interval.add (Block002.row_sound (111 : Fin 128)) (range361 z hz) (range366 z hz)

theorem range368 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b368 (u368 z) :=
  Interval.neg (Block002.row_sound (112 : Fin 128)) (range124 z hz)

theorem range369 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b369 (u369 z) :=
  Interval.add (Block002.row_sound (113 : Fin 128)) (range162 z hz) (range368 z hz)

theorem range370 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b370 (u370 z) :=
  Interval.neg (Block002.row_sound (114 : Fin 128)) (range128 z hz)

theorem range371 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b371 (u371 z) :=
  Interval.add (Block002.row_sound (115 : Fin 128)) (range163 z hz) (range370 z hz)

theorem range372 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b372 (u372 z) :=
  Interval.add (Block002.row_sound (116 : Fin 128)) (range181 z hz) (range368 z hz)

theorem range373 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b373 (u373 z) :=
  Interval.add (Block002.row_sound (117 : Fin 128)) (range198 z hz) (range370 z hz)

theorem range374 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b374 (u374 z) :=
  Interval.mul (Block002.row_sound (118 : Fin 128)) (range369 z hz) (range373 z hz)

theorem range375 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b375 (u375 z) :=
  Interval.mul (Block002.row_sound (119 : Fin 128)) (range371 z hz) (range372 z hz)

theorem range376 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b376 (u376 z) :=
  Interval.neg (Block002.row_sound (120 : Fin 128)) (range375 z hz)

theorem range377 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b377 (u377 z) :=
  Interval.add (Block002.row_sound (121 : Fin 128)) (range374 z hz) (range376 z hz)

theorem range378 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b378 (u378 z) :=
  Interval.mul (Block002.row_sound (122 : Fin 128)) (range369 z hz) (range369 z hz)

theorem range379 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b379 (u379 z) :=
  Interval.mul (Block002.row_sound (123 : Fin 128)) (range12 z hz) (range371 z hz)

theorem range380 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b380 (u380 z) :=
  Interval.mul (Block002.row_sound (124 : Fin 128)) (range379 z hz) (range371 z hz)

theorem range381 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b381 (u381 z) :=
  Interval.add (Block002.row_sound (125 : Fin 128)) (range378 z hz) (range380 z hz)

theorem range382 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b382 (u382 z) :=
  Interval.mul (Block002.row_sound (126 : Fin 128)) (range381 z hz) (range373 z hz)

theorem range383 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b383 (u383 z) :=
  Interval.mul (Block002.row_sound (127 : Fin 128)) (range372 z hz) (range372 z hz)

end DiskCovering.N27.Upper.Circuit
