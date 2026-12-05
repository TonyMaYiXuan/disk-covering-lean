module

public import DiskCovering.N27.Upper.Ranges.Block002
meta import DiskCovering.N27.Upper.Ranges.Block002
public import DiskCovering.N27.Upper.RangeData.Block003
meta import DiskCovering.N27.Upper.RangeData.Block003

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block003

def rows : Array IntervalCheckRow.Row := #[
  .mul b12 b373 b384,
  .mul b384 b373 b385,
  .add b383 b385 b386,
  .mul b386 b371 b387,
  .neg b387 b388,
  .add b382 b388 b389,
  .mul b16 b377 b390,
  .inv b390 b391,
  .mul b389 b391 b392,
  .add b124 b392 b393,
  .mul b369 b386 b394,
  .mul b372 b381 b395,
  .neg b395 b396,
  .add b394 b396 b397,
  .mul b343 b377 b398,
  .inv b398 b399,
  .mul b397 b399 b400,
  .add b128 b400 b401,
  .neg b162 b402,
  .add b138 b402 b403,
  .neg b163 b404,
  .add b143 b404 b405,
  .add b189 b402 b406,
  .add b193 b404 b407,
  .mul b403 b407 b408,
  .mul b405 b406 b409,
  .neg b409 b410,
  .add b408 b410 b411,
  .mul b403 b403 b412,
  .mul b12 b405 b413,
  .mul b413 b405 b414,
  .add b412 b414 b415,
  .mul b415 b407 b416,
  .mul b406 b406 b417,
  .mul b12 b407 b418,
  .mul b418 b407 b419,
  .add b417 b419 b420,
  .mul b420 b405 b421,
  .neg b421 b422,
  .add b416 b422 b423,
  .mul b16 b411 b424,
  .inv b424 b425,
  .mul b423 b425 b426,
  .add b162 b426 b427,
  .mul b403 b420 b428,
  .mul b406 b415 b429,
  .neg b429 b430,
  .add b428 b430 b431,
  .mul b343 b411 b432,
  .inv b432 b433,
  .mul b431 b433 b434,
  .add b163 b434 b435,
  .mul b10 b305 b436,
  .add b91 b436 b437,
  .mul b91 b305 b438,
  .add b437 b438 b439,
  .add b91 b438 b440,
  .add b440 b436 b441,
  .mul b100 b298 b442,
  .add b91 b442 b443,
  .mul b103 b302 b444,
  .add b443 b444 b445,
  .mul b106 b298 b446,
  .add b91 b446 b447,
  .mul b100 b302 b448,
  .add b447 b448 b449,
  .neg b105 b450,
  .add b113 b450 b451,
  .neg b110 b452,
  .add b119 b452 b453,
  .add b210 b450 b454,
  .add b213 b452 b455,
  .mul b451 b455 b456,
  .mul b453 b454 b457,
  .neg b457 b458,
  .add b456 b458 b459,
  .mul b451 b451 b460,
  .mul b12 b453 b461,
  .mul b461 b453 b462,
  .add b460 b462 b463,
  .mul b463 b455 b464,
  .mul b454 b454 b465,
  .mul b12 b455 b466,
  .mul b466 b455 b467,
  .add b465 b467 b468,
  .mul b468 b453 b469,
  .neg b469 b470,
  .add b464 b470 b471,
  .mul b16 b459 b472,
  .inv b472 b473,
  .mul b471 b473 b474,
  .add b105 b474 b475,
  .mul b451 b468 b476,
  .mul b454 b463 b477,
  .neg b477 b478,
  .add b476 b478 b479,
  .mul b343 b459 b480,
  .inv b480 b481,
  .mul b479 b481 b482,
  .add b110 b482 b483,
  .mul b100 b296 b484,
  .add b91 b484 b485,
  .mul b103 b300 b486,
  .add b485 b486 b487,
  .mul b106 b296 b488,
  .add b91 b488 b489,
  .mul b100 b300 b490,
  .add b489 b490 b491,
  .mul b111 b302 b492,
  .add b443 b492 b493,
  .mul b106 b302 b494,
  .add b447 b494 b495,
  .mul b111 b300 b496,
  .add b485 b496 b497,
  .mul b106 b300 b498,
  .add b489 b498 b499,
  .neg b132 b500,
  .add b148 b500 b501,
  .neg b136 b502,
  .add b152 b502 b503,
  .add b195 b500 b504,
  .add b200 b502 b505,
  .mul b501 b505 b506,
  .mul b503 b504 b507,
  .neg b507 b508,
  .add b506 b508 b509,
  .mul b501 b501 b510,
  .mul b12 b503 b511]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block003

theorem range384 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b384 (u384 z) :=
  Interval.mul (Block003.row_sound (0 : Fin 128)) (range12 z hz) (range373 z hz)

theorem range385 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b385 (u385 z) :=
  Interval.mul (Block003.row_sound (1 : Fin 128)) (range384 z hz) (range373 z hz)

theorem range386 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b386 (u386 z) :=
  Interval.add (Block003.row_sound (2 : Fin 128)) (range383 z hz) (range385 z hz)

theorem range387 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b387 (u387 z) :=
  Interval.mul (Block003.row_sound (3 : Fin 128)) (range386 z hz) (range371 z hz)

theorem range388 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b388 (u388 z) :=
  Interval.neg (Block003.row_sound (4 : Fin 128)) (range387 z hz)

theorem range389 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b389 (u389 z) :=
  Interval.add (Block003.row_sound (5 : Fin 128)) (range382 z hz) (range388 z hz)

theorem range390 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b390 (u390 z) :=
  Interval.mul (Block003.row_sound (6 : Fin 128)) (range16 z hz) (range377 z hz)

theorem range391 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b391 (u391 z) :=
  Interval.inv (Block003.row_sound (7 : Fin 128)) (range390 z hz)

theorem range392 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b392 (u392 z) :=
  Interval.mul (Block003.row_sound (8 : Fin 128)) (range389 z hz) (range391 z hz)

theorem range393 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b393 (u393 z) :=
  Interval.add (Block003.row_sound (9 : Fin 128)) (range124 z hz) (range392 z hz)

theorem range394 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b394 (u394 z) :=
  Interval.mul (Block003.row_sound (10 : Fin 128)) (range369 z hz) (range386 z hz)

theorem range395 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b395 (u395 z) :=
  Interval.mul (Block003.row_sound (11 : Fin 128)) (range372 z hz) (range381 z hz)

theorem range396 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b396 (u396 z) :=
  Interval.neg (Block003.row_sound (12 : Fin 128)) (range395 z hz)

theorem range397 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b397 (u397 z) :=
  Interval.add (Block003.row_sound (13 : Fin 128)) (range394 z hz) (range396 z hz)

theorem range398 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b398 (u398 z) :=
  Interval.mul (Block003.row_sound (14 : Fin 128)) (range343 z hz) (range377 z hz)

theorem range399 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b399 (u399 z) :=
  Interval.inv (Block003.row_sound (15 : Fin 128)) (range398 z hz)

theorem range400 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b400 (u400 z) :=
  Interval.mul (Block003.row_sound (16 : Fin 128)) (range397 z hz) (range399 z hz)

theorem range401 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b401 (u401 z) :=
  Interval.add (Block003.row_sound (17 : Fin 128)) (range128 z hz) (range400 z hz)

theorem range402 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b402 (u402 z) :=
  Interval.neg (Block003.row_sound (18 : Fin 128)) (range162 z hz)

theorem range403 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b403 (u403 z) :=
  Interval.add (Block003.row_sound (19 : Fin 128)) (range138 z hz) (range402 z hz)

theorem range404 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b404 (u404 z) :=
  Interval.neg (Block003.row_sound (20 : Fin 128)) (range163 z hz)

theorem range405 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b405 (u405 z) :=
  Interval.add (Block003.row_sound (21 : Fin 128)) (range143 z hz) (range404 z hz)

theorem range406 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b406 (u406 z) :=
  Interval.add (Block003.row_sound (22 : Fin 128)) (range189 z hz) (range402 z hz)

theorem range407 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b407 (u407 z) :=
  Interval.add (Block003.row_sound (23 : Fin 128)) (range193 z hz) (range404 z hz)

theorem range408 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b408 (u408 z) :=
  Interval.mul (Block003.row_sound (24 : Fin 128)) (range403 z hz) (range407 z hz)

theorem range409 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b409 (u409 z) :=
  Interval.mul (Block003.row_sound (25 : Fin 128)) (range405 z hz) (range406 z hz)

theorem range410 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b410 (u410 z) :=
  Interval.neg (Block003.row_sound (26 : Fin 128)) (range409 z hz)

theorem range411 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b411 (u411 z) :=
  Interval.add (Block003.row_sound (27 : Fin 128)) (range408 z hz) (range410 z hz)

theorem range412 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b412 (u412 z) :=
  Interval.mul (Block003.row_sound (28 : Fin 128)) (range403 z hz) (range403 z hz)

theorem range413 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b413 (u413 z) :=
  Interval.mul (Block003.row_sound (29 : Fin 128)) (range12 z hz) (range405 z hz)

theorem range414 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b414 (u414 z) :=
  Interval.mul (Block003.row_sound (30 : Fin 128)) (range413 z hz) (range405 z hz)

theorem range415 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b415 (u415 z) :=
  Interval.add (Block003.row_sound (31 : Fin 128)) (range412 z hz) (range414 z hz)

theorem range416 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b416 (u416 z) :=
  Interval.mul (Block003.row_sound (32 : Fin 128)) (range415 z hz) (range407 z hz)

theorem range417 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b417 (u417 z) :=
  Interval.mul (Block003.row_sound (33 : Fin 128)) (range406 z hz) (range406 z hz)

theorem range418 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b418 (u418 z) :=
  Interval.mul (Block003.row_sound (34 : Fin 128)) (range12 z hz) (range407 z hz)

theorem range419 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b419 (u419 z) :=
  Interval.mul (Block003.row_sound (35 : Fin 128)) (range418 z hz) (range407 z hz)

theorem range420 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b420 (u420 z) :=
  Interval.add (Block003.row_sound (36 : Fin 128)) (range417 z hz) (range419 z hz)

theorem range421 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b421 (u421 z) :=
  Interval.mul (Block003.row_sound (37 : Fin 128)) (range420 z hz) (range405 z hz)

theorem range422 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b422 (u422 z) :=
  Interval.neg (Block003.row_sound (38 : Fin 128)) (range421 z hz)

theorem range423 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b423 (u423 z) :=
  Interval.add (Block003.row_sound (39 : Fin 128)) (range416 z hz) (range422 z hz)

theorem range424 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b424 (u424 z) :=
  Interval.mul (Block003.row_sound (40 : Fin 128)) (range16 z hz) (range411 z hz)

theorem range425 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b425 (u425 z) :=
  Interval.inv (Block003.row_sound (41 : Fin 128)) (range424 z hz)

theorem range426 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b426 (u426 z) :=
  Interval.mul (Block003.row_sound (42 : Fin 128)) (range423 z hz) (range425 z hz)

theorem range427 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b427 (u427 z) :=
  Interval.add (Block003.row_sound (43 : Fin 128)) (range162 z hz) (range426 z hz)

theorem range428 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b428 (u428 z) :=
  Interval.mul (Block003.row_sound (44 : Fin 128)) (range403 z hz) (range420 z hz)

theorem range429 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b429 (u429 z) :=
  Interval.mul (Block003.row_sound (45 : Fin 128)) (range406 z hz) (range415 z hz)

theorem range430 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b430 (u430 z) :=
  Interval.neg (Block003.row_sound (46 : Fin 128)) (range429 z hz)

theorem range431 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b431 (u431 z) :=
  Interval.add (Block003.row_sound (47 : Fin 128)) (range428 z hz) (range430 z hz)

theorem range432 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b432 (u432 z) :=
  Interval.mul (Block003.row_sound (48 : Fin 128)) (range343 z hz) (range411 z hz)

theorem range433 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b433 (u433 z) :=
  Interval.inv (Block003.row_sound (49 : Fin 128)) (range432 z hz)

theorem range434 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b434 (u434 z) :=
  Interval.mul (Block003.row_sound (50 : Fin 128)) (range431 z hz) (range433 z hz)

theorem range435 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b435 (u435 z) :=
  Interval.add (Block003.row_sound (51 : Fin 128)) (range163 z hz) (range434 z hz)

theorem range436 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b436 (u436 z) :=
  Interval.mul (Block003.row_sound (52 : Fin 128)) (range10 z hz) (range305 z hz)

theorem range437 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b437 (u437 z) :=
  Interval.add (Block003.row_sound (53 : Fin 128)) (range91 z hz) (range436 z hz)

theorem range438 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b438 (u438 z) :=
  Interval.mul (Block003.row_sound (54 : Fin 128)) (range91 z hz) (range305 z hz)

theorem range439 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b439 (u439 z) :=
  Interval.add (Block003.row_sound (55 : Fin 128)) (range437 z hz) (range438 z hz)

theorem range440 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b440 (u440 z) :=
  Interval.add (Block003.row_sound (56 : Fin 128)) (range91 z hz) (range438 z hz)

theorem range441 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b441 (u441 z) :=
  Interval.add (Block003.row_sound (57 : Fin 128)) (range440 z hz) (range436 z hz)

theorem range442 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b442 (u442 z) :=
  Interval.mul (Block003.row_sound (58 : Fin 128)) (range100 z hz) (range298 z hz)

theorem range443 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b443 (u443 z) :=
  Interval.add (Block003.row_sound (59 : Fin 128)) (range91 z hz) (range442 z hz)

theorem range444 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b444 (u444 z) :=
  Interval.mul (Block003.row_sound (60 : Fin 128)) (range103 z hz) (range302 z hz)

theorem range445 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b445 (u445 z) :=
  Interval.add (Block003.row_sound (61 : Fin 128)) (range443 z hz) (range444 z hz)

theorem range446 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b446 (u446 z) :=
  Interval.mul (Block003.row_sound (62 : Fin 128)) (range106 z hz) (range298 z hz)

theorem range447 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b447 (u447 z) :=
  Interval.add (Block003.row_sound (63 : Fin 128)) (range91 z hz) (range446 z hz)

theorem range448 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b448 (u448 z) :=
  Interval.mul (Block003.row_sound (64 : Fin 128)) (range100 z hz) (range302 z hz)

theorem range449 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b449 (u449 z) :=
  Interval.add (Block003.row_sound (65 : Fin 128)) (range447 z hz) (range448 z hz)

theorem range450 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b450 (u450 z) :=
  Interval.neg (Block003.row_sound (66 : Fin 128)) (range105 z hz)

theorem range451 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b451 (u451 z) :=
  Interval.add (Block003.row_sound (67 : Fin 128)) (range113 z hz) (range450 z hz)

theorem range452 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b452 (u452 z) :=
  Interval.neg (Block003.row_sound (68 : Fin 128)) (range110 z hz)

theorem range453 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b453 (u453 z) :=
  Interval.add (Block003.row_sound (69 : Fin 128)) (range119 z hz) (range452 z hz)

theorem range454 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b454 (u454 z) :=
  Interval.add (Block003.row_sound (70 : Fin 128)) (range210 z hz) (range450 z hz)

theorem range455 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b455 (u455 z) :=
  Interval.add (Block003.row_sound (71 : Fin 128)) (range213 z hz) (range452 z hz)

theorem range456 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b456 (u456 z) :=
  Interval.mul (Block003.row_sound (72 : Fin 128)) (range451 z hz) (range455 z hz)

theorem range457 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b457 (u457 z) :=
  Interval.mul (Block003.row_sound (73 : Fin 128)) (range453 z hz) (range454 z hz)

theorem range458 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b458 (u458 z) :=
  Interval.neg (Block003.row_sound (74 : Fin 128)) (range457 z hz)

theorem range459 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b459 (u459 z) :=
  Interval.add (Block003.row_sound (75 : Fin 128)) (range456 z hz) (range458 z hz)

theorem range460 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b460 (u460 z) :=
  Interval.mul (Block003.row_sound (76 : Fin 128)) (range451 z hz) (range451 z hz)

theorem range461 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b461 (u461 z) :=
  Interval.mul (Block003.row_sound (77 : Fin 128)) (range12 z hz) (range453 z hz)

theorem range462 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b462 (u462 z) :=
  Interval.mul (Block003.row_sound (78 : Fin 128)) (range461 z hz) (range453 z hz)

theorem range463 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b463 (u463 z) :=
  Interval.add (Block003.row_sound (79 : Fin 128)) (range460 z hz) (range462 z hz)

theorem range464 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b464 (u464 z) :=
  Interval.mul (Block003.row_sound (80 : Fin 128)) (range463 z hz) (range455 z hz)

theorem range465 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b465 (u465 z) :=
  Interval.mul (Block003.row_sound (81 : Fin 128)) (range454 z hz) (range454 z hz)

theorem range466 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b466 (u466 z) :=
  Interval.mul (Block003.row_sound (82 : Fin 128)) (range12 z hz) (range455 z hz)

theorem range467 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b467 (u467 z) :=
  Interval.mul (Block003.row_sound (83 : Fin 128)) (range466 z hz) (range455 z hz)

theorem range468 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b468 (u468 z) :=
  Interval.add (Block003.row_sound (84 : Fin 128)) (range465 z hz) (range467 z hz)

theorem range469 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b469 (u469 z) :=
  Interval.mul (Block003.row_sound (85 : Fin 128)) (range468 z hz) (range453 z hz)

theorem range470 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b470 (u470 z) :=
  Interval.neg (Block003.row_sound (86 : Fin 128)) (range469 z hz)

theorem range471 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b471 (u471 z) :=
  Interval.add (Block003.row_sound (87 : Fin 128)) (range464 z hz) (range470 z hz)

theorem range472 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b472 (u472 z) :=
  Interval.mul (Block003.row_sound (88 : Fin 128)) (range16 z hz) (range459 z hz)

theorem range473 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b473 (u473 z) :=
  Interval.inv (Block003.row_sound (89 : Fin 128)) (range472 z hz)

theorem range474 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b474 (u474 z) :=
  Interval.mul (Block003.row_sound (90 : Fin 128)) (range471 z hz) (range473 z hz)

theorem range475 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b475 (u475 z) :=
  Interval.add (Block003.row_sound (91 : Fin 128)) (range105 z hz) (range474 z hz)

theorem range476 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b476 (u476 z) :=
  Interval.mul (Block003.row_sound (92 : Fin 128)) (range451 z hz) (range468 z hz)

theorem range477 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b477 (u477 z) :=
  Interval.mul (Block003.row_sound (93 : Fin 128)) (range454 z hz) (range463 z hz)

theorem range478 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b478 (u478 z) :=
  Interval.neg (Block003.row_sound (94 : Fin 128)) (range477 z hz)

theorem range479 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b479 (u479 z) :=
  Interval.add (Block003.row_sound (95 : Fin 128)) (range476 z hz) (range478 z hz)

theorem range480 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b480 (u480 z) :=
  Interval.mul (Block003.row_sound (96 : Fin 128)) (range343 z hz) (range459 z hz)

theorem range481 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b481 (u481 z) :=
  Interval.inv (Block003.row_sound (97 : Fin 128)) (range480 z hz)

theorem range482 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b482 (u482 z) :=
  Interval.mul (Block003.row_sound (98 : Fin 128)) (range479 z hz) (range481 z hz)

theorem range483 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b483 (u483 z) :=
  Interval.add (Block003.row_sound (99 : Fin 128)) (range110 z hz) (range482 z hz)

theorem range484 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b484 (u484 z) :=
  Interval.mul (Block003.row_sound (100 : Fin 128)) (range100 z hz) (range296 z hz)

theorem range485 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b485 (u485 z) :=
  Interval.add (Block003.row_sound (101 : Fin 128)) (range91 z hz) (range484 z hz)

theorem range486 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b486 (u486 z) :=
  Interval.mul (Block003.row_sound (102 : Fin 128)) (range103 z hz) (range300 z hz)

theorem range487 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b487 (u487 z) :=
  Interval.add (Block003.row_sound (103 : Fin 128)) (range485 z hz) (range486 z hz)

theorem range488 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b488 (u488 z) :=
  Interval.mul (Block003.row_sound (104 : Fin 128)) (range106 z hz) (range296 z hz)

theorem range489 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b489 (u489 z) :=
  Interval.add (Block003.row_sound (105 : Fin 128)) (range91 z hz) (range488 z hz)

theorem range490 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b490 (u490 z) :=
  Interval.mul (Block003.row_sound (106 : Fin 128)) (range100 z hz) (range300 z hz)

theorem range491 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b491 (u491 z) :=
  Interval.add (Block003.row_sound (107 : Fin 128)) (range489 z hz) (range490 z hz)

theorem range492 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b492 (u492 z) :=
  Interval.mul (Block003.row_sound (108 : Fin 128)) (range111 z hz) (range302 z hz)

theorem range493 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b493 (u493 z) :=
  Interval.add (Block003.row_sound (109 : Fin 128)) (range443 z hz) (range492 z hz)

theorem range494 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b494 (u494 z) :=
  Interval.mul (Block003.row_sound (110 : Fin 128)) (range106 z hz) (range302 z hz)

theorem range495 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b495 (u495 z) :=
  Interval.add (Block003.row_sound (111 : Fin 128)) (range447 z hz) (range494 z hz)

theorem range496 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b496 (u496 z) :=
  Interval.mul (Block003.row_sound (112 : Fin 128)) (range111 z hz) (range300 z hz)

theorem range497 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b497 (u497 z) :=
  Interval.add (Block003.row_sound (113 : Fin 128)) (range485 z hz) (range496 z hz)

theorem range498 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b498 (u498 z) :=
  Interval.mul (Block003.row_sound (114 : Fin 128)) (range106 z hz) (range300 z hz)

theorem range499 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b499 (u499 z) :=
  Interval.add (Block003.row_sound (115 : Fin 128)) (range489 z hz) (range498 z hz)

theorem range500 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b500 (u500 z) :=
  Interval.neg (Block003.row_sound (116 : Fin 128)) (range132 z hz)

theorem range501 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b501 (u501 z) :=
  Interval.add (Block003.row_sound (117 : Fin 128)) (range148 z hz) (range500 z hz)

theorem range502 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b502 (u502 z) :=
  Interval.neg (Block003.row_sound (118 : Fin 128)) (range136 z hz)

theorem range503 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b503 (u503 z) :=
  Interval.add (Block003.row_sound (119 : Fin 128)) (range152 z hz) (range502 z hz)

theorem range504 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b504 (u504 z) :=
  Interval.add (Block003.row_sound (120 : Fin 128)) (range195 z hz) (range500 z hz)

theorem range505 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b505 (u505 z) :=
  Interval.add (Block003.row_sound (121 : Fin 128)) (range200 z hz) (range502 z hz)

theorem range506 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b506 (u506 z) :=
  Interval.mul (Block003.row_sound (122 : Fin 128)) (range501 z hz) (range505 z hz)

theorem range507 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b507 (u507 z) :=
  Interval.mul (Block003.row_sound (123 : Fin 128)) (range503 z hz) (range504 z hz)

theorem range508 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b508 (u508 z) :=
  Interval.neg (Block003.row_sound (124 : Fin 128)) (range507 z hz)

theorem range509 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b509 (u509 z) :=
  Interval.add (Block003.row_sound (125 : Fin 128)) (range506 z hz) (range508 z hz)

theorem range510 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b510 (u510 z) :=
  Interval.mul (Block003.row_sound (126 : Fin 128)) (range501 z hz) (range501 z hz)

theorem range511 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b511 (u511 z) :=
  Interval.mul (Block003.row_sound (127 : Fin 128)) (range12 z hz) (range503 z hz)

end DiskCovering.N27.Upper.Circuit
