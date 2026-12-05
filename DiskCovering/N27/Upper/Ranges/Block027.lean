module

public import DiskCovering.N27.Upper.Ranges.Block026
meta import DiskCovering.N27.Upper.Ranges.Block026
public import DiskCovering.N27.Upper.RangeData.Block027
meta import DiskCovering.N27.Upper.RangeData.Block027

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block027

def rows : Array IntervalCheckRow.Row := #[
  .add b393 b1805 b3456,
  .add b401 b1807 b3457,
  .mul b3456 b3456 b3458,
  .mul b12 b3457 b3459,
  .mul b3459 b3457 b3460,
  .add b3458 b3460 b3461,
  .neg b3461 b3462,
  .add b3417 b3462 b3463,
  .add b427 b402 b3464,
  .add b435 b404 b3465,
  .mul b3464 b3464 b3466,
  .mul b12 b3465 b3467,
  .mul b3467 b3465 b3468,
  .add b3466 b3468 b3469,
  .neg b3469 b3470,
  .add b3417 b3470 b3471,
  .add b427 b613 b3472,
  .add b435 b2798 b3473,
  .mul b3472 b3472 b3474,
  .mul b12 b3473 b3475,
  .mul b3475 b3473 b3476,
  .add b3474 b3476 b3477,
  .neg b3477 b3478,
  .add b3417 b3478 b3479,
  .add b427 b1304 b3480,
  .add b435 b1782 b3481,
  .mul b3480 b3480 b3482,
  .mul b12 b3481 b3483,
  .mul b3483 b3481 b3484,
  .add b3482 b3484 b3485,
  .neg b3485 b3486,
  .add b3417 b3486 b3487,
  .add b475 b450 b3488,
  .add b483 b452 b3489,
  .mul b3488 b3488 b3490,
  .mul b12 b3489 b3491,
  .mul b3491 b3489 b3492,
  .add b3490 b3492 b3493,
  .neg b3493 b3494,
  .add b3417 b3494 b3495,
  .add b475 b576 b3496,
  .add b483 b2690 b3497,
  .mul b3496 b3496 b3498,
  .mul b12 b3497 b3499,
  .mul b3499 b3497 b3500,
  .add b3498 b3500 b3501,
  .neg b3501 b3502,
  .add b3417 b3502 b3503,
  .add b475 b1684 b3504,
  .add b483 b1686 b3505,
  .mul b3504 b3504 b3506,
  .mul b12 b3505 b3507,
  .mul b3507 b3505 b3508,
  .add b3506 b3508 b3509,
  .neg b3509 b3510,
  .add b3417 b3510 b3511,
  .add b525 b500 b3512,
  .add b533 b502 b3513,
  .mul b3512 b3512 b3514,
  .mul b12 b3513 b3515,
  .mul b3515 b3513 b3516,
  .add b3514 b3516 b3517,
  .neg b3517 b3518,
  .add b3417 b3518 b3519,
  .add b525 b534 b3520,
  .add b533 b536 b3521,
  .mul b3520 b3520 b3522,
  .mul b12 b3521 b3523,
  .mul b3523 b3521 b3524,
  .add b3522 b3524 b3525,
  .neg b3525 b3526,
  .add b3417 b3526 b3527,
  .add b525 b1517 b3528,
  .add b533 b1573 b3529,
  .mul b3528 b3528 b3530,
  .mul b12 b3529 b3531,
  .mul b3531 b3529 b3532,
  .add b3530 b3532 b3533,
  .neg b3533 b3534,
  .add b3417 b3534 b3535,
  .add b559 b534 b3536,
  .add b567 b536 b3537,
  .mul b3536 b3536 b3538,
  .mul b12 b3537 b3539,
  .mul b3539 b3537 b3540,
  .add b3538 b3540 b3541,
  .neg b3541 b3542,
  .add b3417 b3542 b3543,
  .add b559 b500 b3544,
  .add b567 b2499 b3545,
  .mul b3544 b3544 b3546,
  .mul b12 b3545 b3547,
  .mul b3547 b3545 b3548,
  .add b3546 b3548 b3549,
  .neg b3549 b3550,
  .add b3417 b3550 b3551,
  .add b559 b1517 b3552,
  .add b567 b1519 b3553,
  .mul b3552 b3552 b3554,
  .mul b12 b3553 b3555,
  .mul b3555 b3553 b3556,
  .add b3554 b3556 b3557,
  .neg b3557 b3558,
  .add b3417 b3558 b3559,
  .add b601 b576 b3560,
  .add b609 b578 b3561,
  .mul b3560 b3560 b3562,
  .mul b12 b3561 b3563,
  .mul b3563 b3561 b3564,
  .add b3562 b3564 b3565,
  .neg b3565 b3566,
  .add b3417 b3566 b3567,
  .add b601 b450 b3568,
  .add b609 b2392 b3569,
  .mul b3568 b3568 b3570,
  .mul b12 b3569 b3571,
  .mul b3571 b3569 b3572,
  .add b3570 b3572 b3573,
  .neg b3573 b3574,
  .add b3417 b3574 b3575,
  .add b601 b1417 b3576,
  .add b609 b1419 b3577,
  .mul b3576 b3576 b3578,
  .mul b12 b3577 b3579,
  .mul b3579 b3577 b3580,
  .add b3578 b3580 b3581,
  .neg b3581 b3582,
  .add b3417 b3582 b3583]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block027

theorem range3456 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3456 (u3456 z) :=
  Interval.add (Block027.row_sound (0 : Fin 128)) (range393 z hz) (range1805 z hz)

theorem range3457 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3457 (u3457 z) :=
  Interval.add (Block027.row_sound (1 : Fin 128)) (range401 z hz) (range1807 z hz)

theorem range3458 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3458 (u3458 z) :=
  Interval.mul (Block027.row_sound (2 : Fin 128)) (range3456 z hz) (range3456 z hz)

theorem range3459 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3459 (u3459 z) :=
  Interval.mul (Block027.row_sound (3 : Fin 128)) (range12 z hz) (range3457 z hz)

theorem range3460 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3460 (u3460 z) :=
  Interval.mul (Block027.row_sound (4 : Fin 128)) (range3459 z hz) (range3457 z hz)

theorem range3461 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3461 (u3461 z) :=
  Interval.add (Block027.row_sound (5 : Fin 128)) (range3458 z hz) (range3460 z hz)

theorem range3462 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3462 (u3462 z) :=
  Interval.neg (Block027.row_sound (6 : Fin 128)) (range3461 z hz)

theorem range3463 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3463 (u3463 z) :=
  Interval.add (Block027.row_sound (7 : Fin 128)) (range3417 z hz) (range3462 z hz)

theorem range3464 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3464 (u3464 z) :=
  Interval.add (Block027.row_sound (8 : Fin 128)) (range427 z hz) (range402 z hz)

theorem range3465 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3465 (u3465 z) :=
  Interval.add (Block027.row_sound (9 : Fin 128)) (range435 z hz) (range404 z hz)

theorem range3466 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3466 (u3466 z) :=
  Interval.mul (Block027.row_sound (10 : Fin 128)) (range3464 z hz) (range3464 z hz)

theorem range3467 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3467 (u3467 z) :=
  Interval.mul (Block027.row_sound (11 : Fin 128)) (range12 z hz) (range3465 z hz)

theorem range3468 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3468 (u3468 z) :=
  Interval.mul (Block027.row_sound (12 : Fin 128)) (range3467 z hz) (range3465 z hz)

theorem range3469 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3469 (u3469 z) :=
  Interval.add (Block027.row_sound (13 : Fin 128)) (range3466 z hz) (range3468 z hz)

theorem range3470 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3470 (u3470 z) :=
  Interval.neg (Block027.row_sound (14 : Fin 128)) (range3469 z hz)

theorem range3471 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3471 (u3471 z) :=
  Interval.add (Block027.row_sound (15 : Fin 128)) (range3417 z hz) (range3470 z hz)

theorem range3472 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3472 (u3472 z) :=
  Interval.add (Block027.row_sound (16 : Fin 128)) (range427 z hz) (range613 z hz)

theorem range3473 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3473 (u3473 z) :=
  Interval.add (Block027.row_sound (17 : Fin 128)) (range435 z hz) (range2798 z hz)

theorem range3474 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3474 (u3474 z) :=
  Interval.mul (Block027.row_sound (18 : Fin 128)) (range3472 z hz) (range3472 z hz)

theorem range3475 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3475 (u3475 z) :=
  Interval.mul (Block027.row_sound (19 : Fin 128)) (range12 z hz) (range3473 z hz)

theorem range3476 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3476 (u3476 z) :=
  Interval.mul (Block027.row_sound (20 : Fin 128)) (range3475 z hz) (range3473 z hz)

theorem range3477 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3477 (u3477 z) :=
  Interval.add (Block027.row_sound (21 : Fin 128)) (range3474 z hz) (range3476 z hz)

theorem range3478 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3478 (u3478 z) :=
  Interval.neg (Block027.row_sound (22 : Fin 128)) (range3477 z hz)

theorem range3479 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3479 (u3479 z) :=
  Interval.add (Block027.row_sound (23 : Fin 128)) (range3417 z hz) (range3478 z hz)

theorem range3480 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3480 (u3480 z) :=
  Interval.add (Block027.row_sound (24 : Fin 128)) (range427 z hz) (range1304 z hz)

theorem range3481 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3481 (u3481 z) :=
  Interval.add (Block027.row_sound (25 : Fin 128)) (range435 z hz) (range1782 z hz)

theorem range3482 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3482 (u3482 z) :=
  Interval.mul (Block027.row_sound (26 : Fin 128)) (range3480 z hz) (range3480 z hz)

theorem range3483 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3483 (u3483 z) :=
  Interval.mul (Block027.row_sound (27 : Fin 128)) (range12 z hz) (range3481 z hz)

theorem range3484 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3484 (u3484 z) :=
  Interval.mul (Block027.row_sound (28 : Fin 128)) (range3483 z hz) (range3481 z hz)

theorem range3485 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3485 (u3485 z) :=
  Interval.add (Block027.row_sound (29 : Fin 128)) (range3482 z hz) (range3484 z hz)

theorem range3486 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3486 (u3486 z) :=
  Interval.neg (Block027.row_sound (30 : Fin 128)) (range3485 z hz)

theorem range3487 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3487 (u3487 z) :=
  Interval.add (Block027.row_sound (31 : Fin 128)) (range3417 z hz) (range3486 z hz)

theorem range3488 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3488 (u3488 z) :=
  Interval.add (Block027.row_sound (32 : Fin 128)) (range475 z hz) (range450 z hz)

theorem range3489 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3489 (u3489 z) :=
  Interval.add (Block027.row_sound (33 : Fin 128)) (range483 z hz) (range452 z hz)

theorem range3490 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3490 (u3490 z) :=
  Interval.mul (Block027.row_sound (34 : Fin 128)) (range3488 z hz) (range3488 z hz)

theorem range3491 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3491 (u3491 z) :=
  Interval.mul (Block027.row_sound (35 : Fin 128)) (range12 z hz) (range3489 z hz)

theorem range3492 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3492 (u3492 z) :=
  Interval.mul (Block027.row_sound (36 : Fin 128)) (range3491 z hz) (range3489 z hz)

theorem range3493 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3493 (u3493 z) :=
  Interval.add (Block027.row_sound (37 : Fin 128)) (range3490 z hz) (range3492 z hz)

theorem range3494 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3494 (u3494 z) :=
  Interval.neg (Block027.row_sound (38 : Fin 128)) (range3493 z hz)

theorem range3495 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3495 (u3495 z) :=
  Interval.add (Block027.row_sound (39 : Fin 128)) (range3417 z hz) (range3494 z hz)

theorem range3496 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3496 (u3496 z) :=
  Interval.add (Block027.row_sound (40 : Fin 128)) (range475 z hz) (range576 z hz)

theorem range3497 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3497 (u3497 z) :=
  Interval.add (Block027.row_sound (41 : Fin 128)) (range483 z hz) (range2690 z hz)

theorem range3498 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3498 (u3498 z) :=
  Interval.mul (Block027.row_sound (42 : Fin 128)) (range3496 z hz) (range3496 z hz)

theorem range3499 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3499 (u3499 z) :=
  Interval.mul (Block027.row_sound (43 : Fin 128)) (range12 z hz) (range3497 z hz)

theorem range3500 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3500 (u3500 z) :=
  Interval.mul (Block027.row_sound (44 : Fin 128)) (range3499 z hz) (range3497 z hz)

theorem range3501 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3501 (u3501 z) :=
  Interval.add (Block027.row_sound (45 : Fin 128)) (range3498 z hz) (range3500 z hz)

theorem range3502 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3502 (u3502 z) :=
  Interval.neg (Block027.row_sound (46 : Fin 128)) (range3501 z hz)

theorem range3503 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3503 (u3503 z) :=
  Interval.add (Block027.row_sound (47 : Fin 128)) (range3417 z hz) (range3502 z hz)

theorem range3504 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3504 (u3504 z) :=
  Interval.add (Block027.row_sound (48 : Fin 128)) (range475 z hz) (range1684 z hz)

theorem range3505 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3505 (u3505 z) :=
  Interval.add (Block027.row_sound (49 : Fin 128)) (range483 z hz) (range1686 z hz)

theorem range3506 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3506 (u3506 z) :=
  Interval.mul (Block027.row_sound (50 : Fin 128)) (range3504 z hz) (range3504 z hz)

theorem range3507 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3507 (u3507 z) :=
  Interval.mul (Block027.row_sound (51 : Fin 128)) (range12 z hz) (range3505 z hz)

theorem range3508 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3508 (u3508 z) :=
  Interval.mul (Block027.row_sound (52 : Fin 128)) (range3507 z hz) (range3505 z hz)

theorem range3509 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3509 (u3509 z) :=
  Interval.add (Block027.row_sound (53 : Fin 128)) (range3506 z hz) (range3508 z hz)

theorem range3510 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3510 (u3510 z) :=
  Interval.neg (Block027.row_sound (54 : Fin 128)) (range3509 z hz)

theorem range3511 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3511 (u3511 z) :=
  Interval.add (Block027.row_sound (55 : Fin 128)) (range3417 z hz) (range3510 z hz)

theorem range3512 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3512 (u3512 z) :=
  Interval.add (Block027.row_sound (56 : Fin 128)) (range525 z hz) (range500 z hz)

theorem range3513 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3513 (u3513 z) :=
  Interval.add (Block027.row_sound (57 : Fin 128)) (range533 z hz) (range502 z hz)

theorem range3514 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3514 (u3514 z) :=
  Interval.mul (Block027.row_sound (58 : Fin 128)) (range3512 z hz) (range3512 z hz)

theorem range3515 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3515 (u3515 z) :=
  Interval.mul (Block027.row_sound (59 : Fin 128)) (range12 z hz) (range3513 z hz)

theorem range3516 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3516 (u3516 z) :=
  Interval.mul (Block027.row_sound (60 : Fin 128)) (range3515 z hz) (range3513 z hz)

theorem range3517 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3517 (u3517 z) :=
  Interval.add (Block027.row_sound (61 : Fin 128)) (range3514 z hz) (range3516 z hz)

theorem range3518 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3518 (u3518 z) :=
  Interval.neg (Block027.row_sound (62 : Fin 128)) (range3517 z hz)

theorem range3519 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3519 (u3519 z) :=
  Interval.add (Block027.row_sound (63 : Fin 128)) (range3417 z hz) (range3518 z hz)

theorem range3520 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3520 (u3520 z) :=
  Interval.add (Block027.row_sound (64 : Fin 128)) (range525 z hz) (range534 z hz)

theorem range3521 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3521 (u3521 z) :=
  Interval.add (Block027.row_sound (65 : Fin 128)) (range533 z hz) (range536 z hz)

theorem range3522 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3522 (u3522 z) :=
  Interval.mul (Block027.row_sound (66 : Fin 128)) (range3520 z hz) (range3520 z hz)

theorem range3523 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3523 (u3523 z) :=
  Interval.mul (Block027.row_sound (67 : Fin 128)) (range12 z hz) (range3521 z hz)

theorem range3524 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3524 (u3524 z) :=
  Interval.mul (Block027.row_sound (68 : Fin 128)) (range3523 z hz) (range3521 z hz)

theorem range3525 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3525 (u3525 z) :=
  Interval.add (Block027.row_sound (69 : Fin 128)) (range3522 z hz) (range3524 z hz)

theorem range3526 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3526 (u3526 z) :=
  Interval.neg (Block027.row_sound (70 : Fin 128)) (range3525 z hz)

theorem range3527 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3527 (u3527 z) :=
  Interval.add (Block027.row_sound (71 : Fin 128)) (range3417 z hz) (range3526 z hz)

theorem range3528 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3528 (u3528 z) :=
  Interval.add (Block027.row_sound (72 : Fin 128)) (range525 z hz) (range1517 z hz)

theorem range3529 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3529 (u3529 z) :=
  Interval.add (Block027.row_sound (73 : Fin 128)) (range533 z hz) (range1573 z hz)

theorem range3530 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3530 (u3530 z) :=
  Interval.mul (Block027.row_sound (74 : Fin 128)) (range3528 z hz) (range3528 z hz)

theorem range3531 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3531 (u3531 z) :=
  Interval.mul (Block027.row_sound (75 : Fin 128)) (range12 z hz) (range3529 z hz)

theorem range3532 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3532 (u3532 z) :=
  Interval.mul (Block027.row_sound (76 : Fin 128)) (range3531 z hz) (range3529 z hz)

theorem range3533 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3533 (u3533 z) :=
  Interval.add (Block027.row_sound (77 : Fin 128)) (range3530 z hz) (range3532 z hz)

theorem range3534 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3534 (u3534 z) :=
  Interval.neg (Block027.row_sound (78 : Fin 128)) (range3533 z hz)

theorem range3535 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3535 (u3535 z) :=
  Interval.add (Block027.row_sound (79 : Fin 128)) (range3417 z hz) (range3534 z hz)

theorem range3536 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3536 (u3536 z) :=
  Interval.add (Block027.row_sound (80 : Fin 128)) (range559 z hz) (range534 z hz)

theorem range3537 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3537 (u3537 z) :=
  Interval.add (Block027.row_sound (81 : Fin 128)) (range567 z hz) (range536 z hz)

theorem range3538 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3538 (u3538 z) :=
  Interval.mul (Block027.row_sound (82 : Fin 128)) (range3536 z hz) (range3536 z hz)

theorem range3539 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3539 (u3539 z) :=
  Interval.mul (Block027.row_sound (83 : Fin 128)) (range12 z hz) (range3537 z hz)

theorem range3540 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3540 (u3540 z) :=
  Interval.mul (Block027.row_sound (84 : Fin 128)) (range3539 z hz) (range3537 z hz)

theorem range3541 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3541 (u3541 z) :=
  Interval.add (Block027.row_sound (85 : Fin 128)) (range3538 z hz) (range3540 z hz)

theorem range3542 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3542 (u3542 z) :=
  Interval.neg (Block027.row_sound (86 : Fin 128)) (range3541 z hz)

theorem range3543 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3543 (u3543 z) :=
  Interval.add (Block027.row_sound (87 : Fin 128)) (range3417 z hz) (range3542 z hz)

theorem range3544 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3544 (u3544 z) :=
  Interval.add (Block027.row_sound (88 : Fin 128)) (range559 z hz) (range500 z hz)

theorem range3545 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3545 (u3545 z) :=
  Interval.add (Block027.row_sound (89 : Fin 128)) (range567 z hz) (range2499 z hz)

theorem range3546 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3546 (u3546 z) :=
  Interval.mul (Block027.row_sound (90 : Fin 128)) (range3544 z hz) (range3544 z hz)

theorem range3547 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3547 (u3547 z) :=
  Interval.mul (Block027.row_sound (91 : Fin 128)) (range12 z hz) (range3545 z hz)

theorem range3548 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3548 (u3548 z) :=
  Interval.mul (Block027.row_sound (92 : Fin 128)) (range3547 z hz) (range3545 z hz)

theorem range3549 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3549 (u3549 z) :=
  Interval.add (Block027.row_sound (93 : Fin 128)) (range3546 z hz) (range3548 z hz)

theorem range3550 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3550 (u3550 z) :=
  Interval.neg (Block027.row_sound (94 : Fin 128)) (range3549 z hz)

theorem range3551 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3551 (u3551 z) :=
  Interval.add (Block027.row_sound (95 : Fin 128)) (range3417 z hz) (range3550 z hz)

theorem range3552 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3552 (u3552 z) :=
  Interval.add (Block027.row_sound (96 : Fin 128)) (range559 z hz) (range1517 z hz)

theorem range3553 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3553 (u3553 z) :=
  Interval.add (Block027.row_sound (97 : Fin 128)) (range567 z hz) (range1519 z hz)

theorem range3554 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3554 (u3554 z) :=
  Interval.mul (Block027.row_sound (98 : Fin 128)) (range3552 z hz) (range3552 z hz)

theorem range3555 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3555 (u3555 z) :=
  Interval.mul (Block027.row_sound (99 : Fin 128)) (range12 z hz) (range3553 z hz)

theorem range3556 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3556 (u3556 z) :=
  Interval.mul (Block027.row_sound (100 : Fin 128)) (range3555 z hz) (range3553 z hz)

theorem range3557 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3557 (u3557 z) :=
  Interval.add (Block027.row_sound (101 : Fin 128)) (range3554 z hz) (range3556 z hz)

theorem range3558 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3558 (u3558 z) :=
  Interval.neg (Block027.row_sound (102 : Fin 128)) (range3557 z hz)

theorem range3559 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3559 (u3559 z) :=
  Interval.add (Block027.row_sound (103 : Fin 128)) (range3417 z hz) (range3558 z hz)

theorem range3560 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3560 (u3560 z) :=
  Interval.add (Block027.row_sound (104 : Fin 128)) (range601 z hz) (range576 z hz)

theorem range3561 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3561 (u3561 z) :=
  Interval.add (Block027.row_sound (105 : Fin 128)) (range609 z hz) (range578 z hz)

theorem range3562 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3562 (u3562 z) :=
  Interval.mul (Block027.row_sound (106 : Fin 128)) (range3560 z hz) (range3560 z hz)

theorem range3563 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3563 (u3563 z) :=
  Interval.mul (Block027.row_sound (107 : Fin 128)) (range12 z hz) (range3561 z hz)

theorem range3564 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3564 (u3564 z) :=
  Interval.mul (Block027.row_sound (108 : Fin 128)) (range3563 z hz) (range3561 z hz)

theorem range3565 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3565 (u3565 z) :=
  Interval.add (Block027.row_sound (109 : Fin 128)) (range3562 z hz) (range3564 z hz)

theorem range3566 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3566 (u3566 z) :=
  Interval.neg (Block027.row_sound (110 : Fin 128)) (range3565 z hz)

theorem range3567 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3567 (u3567 z) :=
  Interval.add (Block027.row_sound (111 : Fin 128)) (range3417 z hz) (range3566 z hz)

theorem range3568 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3568 (u3568 z) :=
  Interval.add (Block027.row_sound (112 : Fin 128)) (range601 z hz) (range450 z hz)

theorem range3569 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3569 (u3569 z) :=
  Interval.add (Block027.row_sound (113 : Fin 128)) (range609 z hz) (range2392 z hz)

theorem range3570 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3570 (u3570 z) :=
  Interval.mul (Block027.row_sound (114 : Fin 128)) (range3568 z hz) (range3568 z hz)

theorem range3571 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3571 (u3571 z) :=
  Interval.mul (Block027.row_sound (115 : Fin 128)) (range12 z hz) (range3569 z hz)

theorem range3572 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3572 (u3572 z) :=
  Interval.mul (Block027.row_sound (116 : Fin 128)) (range3571 z hz) (range3569 z hz)

theorem range3573 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3573 (u3573 z) :=
  Interval.add (Block027.row_sound (117 : Fin 128)) (range3570 z hz) (range3572 z hz)

theorem range3574 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3574 (u3574 z) :=
  Interval.neg (Block027.row_sound (118 : Fin 128)) (range3573 z hz)

theorem range3575 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3575 (u3575 z) :=
  Interval.add (Block027.row_sound (119 : Fin 128)) (range3417 z hz) (range3574 z hz)

theorem range3576 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3576 (u3576 z) :=
  Interval.add (Block027.row_sound (120 : Fin 128)) (range601 z hz) (range1417 z hz)

theorem range3577 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3577 (u3577 z) :=
  Interval.add (Block027.row_sound (121 : Fin 128)) (range609 z hz) (range1419 z hz)

theorem range3578 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3578 (u3578 z) :=
  Interval.mul (Block027.row_sound (122 : Fin 128)) (range3576 z hz) (range3576 z hz)

theorem range3579 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3579 (u3579 z) :=
  Interval.mul (Block027.row_sound (123 : Fin 128)) (range12 z hz) (range3577 z hz)

theorem range3580 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3580 (u3580 z) :=
  Interval.mul (Block027.row_sound (124 : Fin 128)) (range3579 z hz) (range3577 z hz)

theorem range3581 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3581 (u3581 z) :=
  Interval.add (Block027.row_sound (125 : Fin 128)) (range3578 z hz) (range3580 z hz)

theorem range3582 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3582 (u3582 z) :=
  Interval.neg (Block027.row_sound (126 : Fin 128)) (range3581 z hz)

theorem range3583 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3583 (u3583 z) :=
  Interval.add (Block027.row_sound (127 : Fin 128)) (range3417 z hz) (range3582 z hz)

end DiskCovering.N27.Upper.Circuit
