module

public import DiskCovering.N27.Upper.Ranges.Block027
meta import DiskCovering.N27.Upper.Ranges.Block027
public import DiskCovering.N27.Upper.RangeData.Block028
meta import DiskCovering.N27.Upper.RangeData.Block028

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block028

def rows : Array IntervalCheckRow.Row := #[
  .add b638 b613 b3584,
  .add b646 b615 b3585,
  .mul b3584 b3584 b3586,
  .mul b12 b3585 b3587,
  .mul b3587 b3585 b3588,
  .add b3586 b3588 b3589,
  .neg b3589 b3590,
  .add b3417 b3590 b3591,
  .add b638 b647 b3592,
  .add b646 b649 b3593,
  .mul b3592 b3592 b3594,
  .mul b12 b3593 b3595,
  .mul b3595 b3593 b3596,
  .add b3594 b3596 b3597,
  .neg b3597 b3598,
  .add b3417 b3598 b3599,
  .add b638 b1304 b3600,
  .add b646 b1306 b3601,
  .mul b3600 b3600 b3602,
  .mul b12 b3601 b3603,
  .mul b3603 b3601 b3604,
  .add b3602 b3604 b3605,
  .neg b3605 b3606,
  .add b3417 b3606 b3607,
  .add b672 b647 b3608,
  .add b680 b649 b3609,
  .mul b3608 b3608 b3610,
  .mul b12 b3609 b3611,
  .mul b3611 b3609 b3612,
  .add b3610 b3612 b3613,
  .neg b3613 b3614,
  .add b3417 b3614 b3615,
  .add b672 b368 b3616,
  .add b680 b2188 b3617,
  .mul b3616 b3616 b3618,
  .mul b12 b3617 b3619,
  .mul b3619 b3617 b3620,
  .add b3618 b3620 b3621,
  .neg b3621 b3622,
  .add b3417 b3622 b3623,
  .add b672 b1805 b3624,
  .add b680 b2109 b3625,
  .mul b3624 b3624 b3626,
  .mul b12 b3625 b3627,
  .mul b3627 b3625 b3628,
  .add b3626 b3628 b3629,
  .neg b3629 b3630,
  .add b3417 b3630 b3631,
  .add b709 b684 b3632,
  .add b717 b686 b3633,
  .mul b3632 b3632 b3634,
  .mul b12 b3633 b3635,
  .mul b3635 b3633 b3636,
  .add b3634 b3636 b3637,
  .neg b3637 b3638,
  .add b3417 b3638 b3639,
  .add b709 b804 b3640,
  .add b717 b806 b3641,
  .mul b3640 b3640 b3642,
  .mul b12 b3641 b3643,
  .mul b3643 b3641 b3644,
  .add b3642 b3644 b3645,
  .neg b3645 b3646,
  .add b3417 b3646 b3647,
  .add b709 b878 b3648,
  .add b717 b880 b3649,
  .mul b3648 b3648 b3650,
  .mul b12 b3649 b3651,
  .mul b3651 b3649 b3652,
  .add b3650 b3652 b3653,
  .neg b3653 b3654,
  .add b3417 b3654 b3655,
  .add b751 b684 b3656,
  .add b759 b686 b3657,
  .mul b3656 b3656 b3658,
  .mul b12 b3657 b3659,
  .mul b3659 b3657 b3660,
  .add b3658 b3660 b3661,
  .neg b3661 b3662,
  .add b3417 b3662 b3663,
  .add b751 b1805 b3664,
  .add b759 b2109 b3665,
  .mul b3664 b3664 b3666,
  .mul b12 b3665 b3667,
  .mul b3667 b3665 b3668,
  .add b3666 b3668 b3669,
  .neg b3669 b3670,
  .add b3417 b3670 b3671,
  .add b751 b1880 b3672,
  .add b759 b1882 b3673,
  .mul b3672 b3672 b3674,
  .mul b12 b3673 b3675,
  .mul b3675 b3673 b3676,
  .add b3674 b3676 b3677,
  .neg b3677 b3678,
  .add b3417 b3678 b3679,
  .add b791 b684 b3680,
  .add b799 b686 b3681,
  .mul b3680 b3680 b3682,
  .mul b12 b3681 b3683,
  .mul b3683 b3681 b3684,
  .add b3682 b3684 b3685,
  .neg b3685 b3686,
  .add b3417 b3686 b3687,
  .add b791 b1417 b3688,
  .add b799 b1419 b3689,
  .mul b3688 b3688 b3690,
  .mul b12 b3689 b3691,
  .mul b3691 b3689 b3692,
  .add b3690 b3692 b3693,
  .neg b3693 b3694,
  .add b3417 b3694 b3695,
  .add b791 b1304 b3696,
  .add b799 b1306 b3697,
  .mul b3696 b3696 b3698,
  .mul b12 b3697 b3699,
  .mul b3699 b3697 b3700,
  .add b3698 b3700 b3701,
  .neg b3701 b3702,
  .add b3417 b3702 b3703,
  .add b829 b804 b3704,
  .add b837 b806 b3705,
  .mul b3704 b3704 b3706,
  .mul b12 b3705 b3707,
  .mul b3707 b3705 b3708,
  .add b3706 b3708 b3709,
  .neg b3709 b3710,
  .add b3417 b3710 b3711]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block028

theorem range3584 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3584 (u3584 z) :=
  Interval.add (Block028.row_sound (0 : Fin 128)) (range638 z hz) (range613 z hz)

theorem range3585 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3585 (u3585 z) :=
  Interval.add (Block028.row_sound (1 : Fin 128)) (range646 z hz) (range615 z hz)

theorem range3586 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3586 (u3586 z) :=
  Interval.mul (Block028.row_sound (2 : Fin 128)) (range3584 z hz) (range3584 z hz)

theorem range3587 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3587 (u3587 z) :=
  Interval.mul (Block028.row_sound (3 : Fin 128)) (range12 z hz) (range3585 z hz)

theorem range3588 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3588 (u3588 z) :=
  Interval.mul (Block028.row_sound (4 : Fin 128)) (range3587 z hz) (range3585 z hz)

theorem range3589 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3589 (u3589 z) :=
  Interval.add (Block028.row_sound (5 : Fin 128)) (range3586 z hz) (range3588 z hz)

theorem range3590 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3590 (u3590 z) :=
  Interval.neg (Block028.row_sound (6 : Fin 128)) (range3589 z hz)

theorem range3591 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3591 (u3591 z) :=
  Interval.add (Block028.row_sound (7 : Fin 128)) (range3417 z hz) (range3590 z hz)

theorem range3592 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3592 (u3592 z) :=
  Interval.add (Block028.row_sound (8 : Fin 128)) (range638 z hz) (range647 z hz)

theorem range3593 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3593 (u3593 z) :=
  Interval.add (Block028.row_sound (9 : Fin 128)) (range646 z hz) (range649 z hz)

theorem range3594 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3594 (u3594 z) :=
  Interval.mul (Block028.row_sound (10 : Fin 128)) (range3592 z hz) (range3592 z hz)

theorem range3595 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3595 (u3595 z) :=
  Interval.mul (Block028.row_sound (11 : Fin 128)) (range12 z hz) (range3593 z hz)

theorem range3596 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3596 (u3596 z) :=
  Interval.mul (Block028.row_sound (12 : Fin 128)) (range3595 z hz) (range3593 z hz)

theorem range3597 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3597 (u3597 z) :=
  Interval.add (Block028.row_sound (13 : Fin 128)) (range3594 z hz) (range3596 z hz)

theorem range3598 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3598 (u3598 z) :=
  Interval.neg (Block028.row_sound (14 : Fin 128)) (range3597 z hz)

theorem range3599 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3599 (u3599 z) :=
  Interval.add (Block028.row_sound (15 : Fin 128)) (range3417 z hz) (range3598 z hz)

theorem range3600 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3600 (u3600 z) :=
  Interval.add (Block028.row_sound (16 : Fin 128)) (range638 z hz) (range1304 z hz)

theorem range3601 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3601 (u3601 z) :=
  Interval.add (Block028.row_sound (17 : Fin 128)) (range646 z hz) (range1306 z hz)

theorem range3602 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3602 (u3602 z) :=
  Interval.mul (Block028.row_sound (18 : Fin 128)) (range3600 z hz) (range3600 z hz)

theorem range3603 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3603 (u3603 z) :=
  Interval.mul (Block028.row_sound (19 : Fin 128)) (range12 z hz) (range3601 z hz)

theorem range3604 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3604 (u3604 z) :=
  Interval.mul (Block028.row_sound (20 : Fin 128)) (range3603 z hz) (range3601 z hz)

theorem range3605 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3605 (u3605 z) :=
  Interval.add (Block028.row_sound (21 : Fin 128)) (range3602 z hz) (range3604 z hz)

theorem range3606 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3606 (u3606 z) :=
  Interval.neg (Block028.row_sound (22 : Fin 128)) (range3605 z hz)

theorem range3607 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3607 (u3607 z) :=
  Interval.add (Block028.row_sound (23 : Fin 128)) (range3417 z hz) (range3606 z hz)

theorem range3608 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3608 (u3608 z) :=
  Interval.add (Block028.row_sound (24 : Fin 128)) (range672 z hz) (range647 z hz)

theorem range3609 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3609 (u3609 z) :=
  Interval.add (Block028.row_sound (25 : Fin 128)) (range680 z hz) (range649 z hz)

theorem range3610 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3610 (u3610 z) :=
  Interval.mul (Block028.row_sound (26 : Fin 128)) (range3608 z hz) (range3608 z hz)

theorem range3611 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3611 (u3611 z) :=
  Interval.mul (Block028.row_sound (27 : Fin 128)) (range12 z hz) (range3609 z hz)

theorem range3612 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3612 (u3612 z) :=
  Interval.mul (Block028.row_sound (28 : Fin 128)) (range3611 z hz) (range3609 z hz)

theorem range3613 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3613 (u3613 z) :=
  Interval.add (Block028.row_sound (29 : Fin 128)) (range3610 z hz) (range3612 z hz)

theorem range3614 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3614 (u3614 z) :=
  Interval.neg (Block028.row_sound (30 : Fin 128)) (range3613 z hz)

theorem range3615 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3615 (u3615 z) :=
  Interval.add (Block028.row_sound (31 : Fin 128)) (range3417 z hz) (range3614 z hz)

theorem range3616 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3616 (u3616 z) :=
  Interval.add (Block028.row_sound (32 : Fin 128)) (range672 z hz) (range368 z hz)

theorem range3617 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3617 (u3617 z) :=
  Interval.add (Block028.row_sound (33 : Fin 128)) (range680 z hz) (range2188 z hz)

theorem range3618 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3618 (u3618 z) :=
  Interval.mul (Block028.row_sound (34 : Fin 128)) (range3616 z hz) (range3616 z hz)

theorem range3619 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3619 (u3619 z) :=
  Interval.mul (Block028.row_sound (35 : Fin 128)) (range12 z hz) (range3617 z hz)

theorem range3620 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3620 (u3620 z) :=
  Interval.mul (Block028.row_sound (36 : Fin 128)) (range3619 z hz) (range3617 z hz)

theorem range3621 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3621 (u3621 z) :=
  Interval.add (Block028.row_sound (37 : Fin 128)) (range3618 z hz) (range3620 z hz)

theorem range3622 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3622 (u3622 z) :=
  Interval.neg (Block028.row_sound (38 : Fin 128)) (range3621 z hz)

theorem range3623 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3623 (u3623 z) :=
  Interval.add (Block028.row_sound (39 : Fin 128)) (range3417 z hz) (range3622 z hz)

theorem range3624 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3624 (u3624 z) :=
  Interval.add (Block028.row_sound (40 : Fin 128)) (range672 z hz) (range1805 z hz)

theorem range3625 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3625 (u3625 z) :=
  Interval.add (Block028.row_sound (41 : Fin 128)) (range680 z hz) (range2109 z hz)

theorem range3626 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3626 (u3626 z) :=
  Interval.mul (Block028.row_sound (42 : Fin 128)) (range3624 z hz) (range3624 z hz)

theorem range3627 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3627 (u3627 z) :=
  Interval.mul (Block028.row_sound (43 : Fin 128)) (range12 z hz) (range3625 z hz)

theorem range3628 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3628 (u3628 z) :=
  Interval.mul (Block028.row_sound (44 : Fin 128)) (range3627 z hz) (range3625 z hz)

theorem range3629 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3629 (u3629 z) :=
  Interval.add (Block028.row_sound (45 : Fin 128)) (range3626 z hz) (range3628 z hz)

theorem range3630 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3630 (u3630 z) :=
  Interval.neg (Block028.row_sound (46 : Fin 128)) (range3629 z hz)

theorem range3631 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3631 (u3631 z) :=
  Interval.add (Block028.row_sound (47 : Fin 128)) (range3417 z hz) (range3630 z hz)

theorem range3632 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3632 (u3632 z) :=
  Interval.add (Block028.row_sound (48 : Fin 128)) (range709 z hz) (range684 z hz)

theorem range3633 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3633 (u3633 z) :=
  Interval.add (Block028.row_sound (49 : Fin 128)) (range717 z hz) (range686 z hz)

theorem range3634 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3634 (u3634 z) :=
  Interval.mul (Block028.row_sound (50 : Fin 128)) (range3632 z hz) (range3632 z hz)

theorem range3635 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3635 (u3635 z) :=
  Interval.mul (Block028.row_sound (51 : Fin 128)) (range12 z hz) (range3633 z hz)

theorem range3636 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3636 (u3636 z) :=
  Interval.mul (Block028.row_sound (52 : Fin 128)) (range3635 z hz) (range3633 z hz)

theorem range3637 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3637 (u3637 z) :=
  Interval.add (Block028.row_sound (53 : Fin 128)) (range3634 z hz) (range3636 z hz)

theorem range3638 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3638 (u3638 z) :=
  Interval.neg (Block028.row_sound (54 : Fin 128)) (range3637 z hz)

theorem range3639 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3639 (u3639 z) :=
  Interval.add (Block028.row_sound (55 : Fin 128)) (range3417 z hz) (range3638 z hz)

theorem range3640 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3640 (u3640 z) :=
  Interval.add (Block028.row_sound (56 : Fin 128)) (range709 z hz) (range804 z hz)

theorem range3641 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3641 (u3641 z) :=
  Interval.add (Block028.row_sound (57 : Fin 128)) (range717 z hz) (range806 z hz)

theorem range3642 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3642 (u3642 z) :=
  Interval.mul (Block028.row_sound (58 : Fin 128)) (range3640 z hz) (range3640 z hz)

theorem range3643 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3643 (u3643 z) :=
  Interval.mul (Block028.row_sound (59 : Fin 128)) (range12 z hz) (range3641 z hz)

theorem range3644 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3644 (u3644 z) :=
  Interval.mul (Block028.row_sound (60 : Fin 128)) (range3643 z hz) (range3641 z hz)

theorem range3645 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3645 (u3645 z) :=
  Interval.add (Block028.row_sound (61 : Fin 128)) (range3642 z hz) (range3644 z hz)

theorem range3646 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3646 (u3646 z) :=
  Interval.neg (Block028.row_sound (62 : Fin 128)) (range3645 z hz)

theorem range3647 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3647 (u3647 z) :=
  Interval.add (Block028.row_sound (63 : Fin 128)) (range3417 z hz) (range3646 z hz)

theorem range3648 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3648 (u3648 z) :=
  Interval.add (Block028.row_sound (64 : Fin 128)) (range709 z hz) (range878 z hz)

theorem range3649 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3649 (u3649 z) :=
  Interval.add (Block028.row_sound (65 : Fin 128)) (range717 z hz) (range880 z hz)

theorem range3650 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3650 (u3650 z) :=
  Interval.mul (Block028.row_sound (66 : Fin 128)) (range3648 z hz) (range3648 z hz)

theorem range3651 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3651 (u3651 z) :=
  Interval.mul (Block028.row_sound (67 : Fin 128)) (range12 z hz) (range3649 z hz)

theorem range3652 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3652 (u3652 z) :=
  Interval.mul (Block028.row_sound (68 : Fin 128)) (range3651 z hz) (range3649 z hz)

theorem range3653 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3653 (u3653 z) :=
  Interval.add (Block028.row_sound (69 : Fin 128)) (range3650 z hz) (range3652 z hz)

theorem range3654 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3654 (u3654 z) :=
  Interval.neg (Block028.row_sound (70 : Fin 128)) (range3653 z hz)

theorem range3655 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3655 (u3655 z) :=
  Interval.add (Block028.row_sound (71 : Fin 128)) (range3417 z hz) (range3654 z hz)

theorem range3656 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3656 (u3656 z) :=
  Interval.add (Block028.row_sound (72 : Fin 128)) (range751 z hz) (range684 z hz)

theorem range3657 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3657 (u3657 z) :=
  Interval.add (Block028.row_sound (73 : Fin 128)) (range759 z hz) (range686 z hz)

theorem range3658 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3658 (u3658 z) :=
  Interval.mul (Block028.row_sound (74 : Fin 128)) (range3656 z hz) (range3656 z hz)

theorem range3659 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3659 (u3659 z) :=
  Interval.mul (Block028.row_sound (75 : Fin 128)) (range12 z hz) (range3657 z hz)

theorem range3660 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3660 (u3660 z) :=
  Interval.mul (Block028.row_sound (76 : Fin 128)) (range3659 z hz) (range3657 z hz)

theorem range3661 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3661 (u3661 z) :=
  Interval.add (Block028.row_sound (77 : Fin 128)) (range3658 z hz) (range3660 z hz)

theorem range3662 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3662 (u3662 z) :=
  Interval.neg (Block028.row_sound (78 : Fin 128)) (range3661 z hz)

theorem range3663 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3663 (u3663 z) :=
  Interval.add (Block028.row_sound (79 : Fin 128)) (range3417 z hz) (range3662 z hz)

theorem range3664 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3664 (u3664 z) :=
  Interval.add (Block028.row_sound (80 : Fin 128)) (range751 z hz) (range1805 z hz)

theorem range3665 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3665 (u3665 z) :=
  Interval.add (Block028.row_sound (81 : Fin 128)) (range759 z hz) (range2109 z hz)

theorem range3666 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3666 (u3666 z) :=
  Interval.mul (Block028.row_sound (82 : Fin 128)) (range3664 z hz) (range3664 z hz)

theorem range3667 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3667 (u3667 z) :=
  Interval.mul (Block028.row_sound (83 : Fin 128)) (range12 z hz) (range3665 z hz)

theorem range3668 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3668 (u3668 z) :=
  Interval.mul (Block028.row_sound (84 : Fin 128)) (range3667 z hz) (range3665 z hz)

theorem range3669 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3669 (u3669 z) :=
  Interval.add (Block028.row_sound (85 : Fin 128)) (range3666 z hz) (range3668 z hz)

theorem range3670 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3670 (u3670 z) :=
  Interval.neg (Block028.row_sound (86 : Fin 128)) (range3669 z hz)

theorem range3671 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3671 (u3671 z) :=
  Interval.add (Block028.row_sound (87 : Fin 128)) (range3417 z hz) (range3670 z hz)

theorem range3672 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3672 (u3672 z) :=
  Interval.add (Block028.row_sound (88 : Fin 128)) (range751 z hz) (range1880 z hz)

theorem range3673 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3673 (u3673 z) :=
  Interval.add (Block028.row_sound (89 : Fin 128)) (range759 z hz) (range1882 z hz)

theorem range3674 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3674 (u3674 z) :=
  Interval.mul (Block028.row_sound (90 : Fin 128)) (range3672 z hz) (range3672 z hz)

theorem range3675 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3675 (u3675 z) :=
  Interval.mul (Block028.row_sound (91 : Fin 128)) (range12 z hz) (range3673 z hz)

theorem range3676 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3676 (u3676 z) :=
  Interval.mul (Block028.row_sound (92 : Fin 128)) (range3675 z hz) (range3673 z hz)

theorem range3677 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3677 (u3677 z) :=
  Interval.add (Block028.row_sound (93 : Fin 128)) (range3674 z hz) (range3676 z hz)

theorem range3678 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3678 (u3678 z) :=
  Interval.neg (Block028.row_sound (94 : Fin 128)) (range3677 z hz)

theorem range3679 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3679 (u3679 z) :=
  Interval.add (Block028.row_sound (95 : Fin 128)) (range3417 z hz) (range3678 z hz)

theorem range3680 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3680 (u3680 z) :=
  Interval.add (Block028.row_sound (96 : Fin 128)) (range791 z hz) (range684 z hz)

theorem range3681 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3681 (u3681 z) :=
  Interval.add (Block028.row_sound (97 : Fin 128)) (range799 z hz) (range686 z hz)

theorem range3682 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3682 (u3682 z) :=
  Interval.mul (Block028.row_sound (98 : Fin 128)) (range3680 z hz) (range3680 z hz)

theorem range3683 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3683 (u3683 z) :=
  Interval.mul (Block028.row_sound (99 : Fin 128)) (range12 z hz) (range3681 z hz)

theorem range3684 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3684 (u3684 z) :=
  Interval.mul (Block028.row_sound (100 : Fin 128)) (range3683 z hz) (range3681 z hz)

theorem range3685 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3685 (u3685 z) :=
  Interval.add (Block028.row_sound (101 : Fin 128)) (range3682 z hz) (range3684 z hz)

theorem range3686 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3686 (u3686 z) :=
  Interval.neg (Block028.row_sound (102 : Fin 128)) (range3685 z hz)

theorem range3687 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3687 (u3687 z) :=
  Interval.add (Block028.row_sound (103 : Fin 128)) (range3417 z hz) (range3686 z hz)

theorem range3688 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3688 (u3688 z) :=
  Interval.add (Block028.row_sound (104 : Fin 128)) (range791 z hz) (range1417 z hz)

theorem range3689 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3689 (u3689 z) :=
  Interval.add (Block028.row_sound (105 : Fin 128)) (range799 z hz) (range1419 z hz)

theorem range3690 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3690 (u3690 z) :=
  Interval.mul (Block028.row_sound (106 : Fin 128)) (range3688 z hz) (range3688 z hz)

theorem range3691 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3691 (u3691 z) :=
  Interval.mul (Block028.row_sound (107 : Fin 128)) (range12 z hz) (range3689 z hz)

theorem range3692 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3692 (u3692 z) :=
  Interval.mul (Block028.row_sound (108 : Fin 128)) (range3691 z hz) (range3689 z hz)

theorem range3693 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3693 (u3693 z) :=
  Interval.add (Block028.row_sound (109 : Fin 128)) (range3690 z hz) (range3692 z hz)

theorem range3694 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3694 (u3694 z) :=
  Interval.neg (Block028.row_sound (110 : Fin 128)) (range3693 z hz)

theorem range3695 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3695 (u3695 z) :=
  Interval.add (Block028.row_sound (111 : Fin 128)) (range3417 z hz) (range3694 z hz)

theorem range3696 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3696 (u3696 z) :=
  Interval.add (Block028.row_sound (112 : Fin 128)) (range791 z hz) (range1304 z hz)

theorem range3697 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3697 (u3697 z) :=
  Interval.add (Block028.row_sound (113 : Fin 128)) (range799 z hz) (range1306 z hz)

theorem range3698 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3698 (u3698 z) :=
  Interval.mul (Block028.row_sound (114 : Fin 128)) (range3696 z hz) (range3696 z hz)

theorem range3699 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3699 (u3699 z) :=
  Interval.mul (Block028.row_sound (115 : Fin 128)) (range12 z hz) (range3697 z hz)

theorem range3700 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3700 (u3700 z) :=
  Interval.mul (Block028.row_sound (116 : Fin 128)) (range3699 z hz) (range3697 z hz)

theorem range3701 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3701 (u3701 z) :=
  Interval.add (Block028.row_sound (117 : Fin 128)) (range3698 z hz) (range3700 z hz)

theorem range3702 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3702 (u3702 z) :=
  Interval.neg (Block028.row_sound (118 : Fin 128)) (range3701 z hz)

theorem range3703 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3703 (u3703 z) :=
  Interval.add (Block028.row_sound (119 : Fin 128)) (range3417 z hz) (range3702 z hz)

theorem range3704 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3704 (u3704 z) :=
  Interval.add (Block028.row_sound (120 : Fin 128)) (range829 z hz) (range804 z hz)

theorem range3705 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3705 (u3705 z) :=
  Interval.add (Block028.row_sound (121 : Fin 128)) (range837 z hz) (range806 z hz)

theorem range3706 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3706 (u3706 z) :=
  Interval.mul (Block028.row_sound (122 : Fin 128)) (range3704 z hz) (range3704 z hz)

theorem range3707 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3707 (u3707 z) :=
  Interval.mul (Block028.row_sound (123 : Fin 128)) (range12 z hz) (range3705 z hz)

theorem range3708 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3708 (u3708 z) :=
  Interval.mul (Block028.row_sound (124 : Fin 128)) (range3707 z hz) (range3705 z hz)

theorem range3709 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3709 (u3709 z) :=
  Interval.add (Block028.row_sound (125 : Fin 128)) (range3706 z hz) (range3708 z hz)

theorem range3710 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3710 (u3710 z) :=
  Interval.neg (Block028.row_sound (126 : Fin 128)) (range3709 z hz)

theorem range3711 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3711 (u3711 z) :=
  Interval.add (Block028.row_sound (127 : Fin 128)) (range3417 z hz) (range3710 z hz)

end DiskCovering.N27.Upper.Circuit
