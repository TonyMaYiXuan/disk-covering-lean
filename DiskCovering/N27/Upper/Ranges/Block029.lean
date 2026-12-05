module

public import DiskCovering.N27.Upper.Ranges.Block028
meta import DiskCovering.N27.Upper.Ranges.Block028
public import DiskCovering.N27.Upper.RangeData.Block029
meta import DiskCovering.N27.Upper.RangeData.Block029

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block029

def rows : Array IntervalCheckRow.Row := #[
  .add b829 b1880 b3712,
  .add b837 b1882 b3713,
  .mul b3712 b3712 b3714,
  .mul b12 b3713 b3715,
  .mul b3715 b3713 b3716,
  .add b3714 b3716 b3717,
  .neg b3717 b3718,
  .add b3417 b3718 b3719,
  .add b829 b1805 b3720,
  .add b837 b1807 b3721,
  .mul b3720 b3720 b3722,
  .mul b12 b3721 b3723,
  .mul b3723 b3721 b3724,
  .add b3722 b3724 b3725,
  .neg b3725 b3726,
  .add b3417 b3726 b3727,
  .add b869 b804 b3728,
  .add b877 b806 b3729,
  .mul b3728 b3728 b3730,
  .mul b12 b3729 b3731,
  .mul b3731 b3729 b3732,
  .add b3730 b3732 b3733,
  .neg b3733 b3734,
  .add b3417 b3734 b3735,
  .add b869 b1304 b3736,
  .add b877 b1782 b3737,
  .mul b3736 b3736 b3738,
  .mul b12 b3737 b3739,
  .mul b3739 b3737 b3740,
  .add b3738 b3740 b3741,
  .neg b3741 b3742,
  .add b3417 b3742 b3743,
  .add b869 b1684 b3744,
  .add b877 b1686 b3745,
  .mul b3744 b3744 b3746,
  .mul b12 b3745 b3747,
  .mul b3747 b3745 b3748,
  .add b3746 b3748 b3749,
  .neg b3749 b3750,
  .add b3417 b3750 b3751,
  .add b903 b878 b3752,
  .add b911 b880 b3753,
  .mul b3752 b3752 b3754,
  .mul b12 b3753 b3755,
  .mul b3755 b3753 b3756,
  .add b3754 b3756 b3757,
  .neg b3757 b3758,
  .add b3417 b3758 b3759,
  .add b903 b1684 b3760,
  .add b911 b1686 b3761,
  .mul b3760 b3760 b3762,
  .mul b12 b3761 b3763,
  .mul b3763 b3761 b3764,
  .add b3762 b3764 b3765,
  .neg b3765 b3766,
  .add b3417 b3766 b3767,
  .add b903 b1517 b3768,
  .add b911 b1573 b3769,
  .mul b3768 b3768 b3770,
  .mul b12 b3769 b3771,
  .mul b3771 b3769 b3772,
  .add b3770 b3772 b3773,
  .neg b3773 b3774,
  .add b3417 b3774 b3775,
  .add b936 b878 b3776,
  .add b944 b880 b3777,
  .mul b3776 b3776 b3778,
  .mul b12 b3777 b3779,
  .mul b3779 b3777 b3780,
  .add b3778 b3780 b3781,
  .neg b3781 b3782,
  .add b3417 b3782 b3783,
  .add b936 b1517 b3784,
  .add b944 b1519 b3785,
  .mul b3784 b3784 b3786,
  .mul b12 b3785 b3787,
  .mul b3787 b3785 b3788,
  .add b3786 b3788 b3789,
  .neg b3789 b3790,
  .add b3417 b3790 b3791,
  .add b936 b1417 b3792,
  .add b944 b1419 b3793,
  .mul b3792 b3792 b3794,
  .mul b12 b3793 b3795,
  .mul b3795 b3793 b3796,
  .add b3794 b3796 b3797,
  .neg b3797 b3798,
  .add b3417 b3798 b3799]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 88 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 88 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 88) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block029

theorem range3712 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3712 (u3712 z) :=
  Interval.add (Block029.row_sound (0 : Fin 88)) (range829 z hz) (range1880 z hz)

theorem range3713 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3713 (u3713 z) :=
  Interval.add (Block029.row_sound (1 : Fin 88)) (range837 z hz) (range1882 z hz)

theorem range3714 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3714 (u3714 z) :=
  Interval.mul (Block029.row_sound (2 : Fin 88)) (range3712 z hz) (range3712 z hz)

theorem range3715 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3715 (u3715 z) :=
  Interval.mul (Block029.row_sound (3 : Fin 88)) (range12 z hz) (range3713 z hz)

theorem range3716 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3716 (u3716 z) :=
  Interval.mul (Block029.row_sound (4 : Fin 88)) (range3715 z hz) (range3713 z hz)

theorem range3717 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3717 (u3717 z) :=
  Interval.add (Block029.row_sound (5 : Fin 88)) (range3714 z hz) (range3716 z hz)

theorem range3718 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3718 (u3718 z) :=
  Interval.neg (Block029.row_sound (6 : Fin 88)) (range3717 z hz)

theorem range3719 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3719 (u3719 z) :=
  Interval.add (Block029.row_sound (7 : Fin 88)) (range3417 z hz) (range3718 z hz)

theorem range3720 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3720 (u3720 z) :=
  Interval.add (Block029.row_sound (8 : Fin 88)) (range829 z hz) (range1805 z hz)

theorem range3721 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3721 (u3721 z) :=
  Interval.add (Block029.row_sound (9 : Fin 88)) (range837 z hz) (range1807 z hz)

theorem range3722 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3722 (u3722 z) :=
  Interval.mul (Block029.row_sound (10 : Fin 88)) (range3720 z hz) (range3720 z hz)

theorem range3723 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3723 (u3723 z) :=
  Interval.mul (Block029.row_sound (11 : Fin 88)) (range12 z hz) (range3721 z hz)

theorem range3724 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3724 (u3724 z) :=
  Interval.mul (Block029.row_sound (12 : Fin 88)) (range3723 z hz) (range3721 z hz)

theorem range3725 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3725 (u3725 z) :=
  Interval.add (Block029.row_sound (13 : Fin 88)) (range3722 z hz) (range3724 z hz)

theorem range3726 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3726 (u3726 z) :=
  Interval.neg (Block029.row_sound (14 : Fin 88)) (range3725 z hz)

theorem range3727 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3727 (u3727 z) :=
  Interval.add (Block029.row_sound (15 : Fin 88)) (range3417 z hz) (range3726 z hz)

theorem range3728 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3728 (u3728 z) :=
  Interval.add (Block029.row_sound (16 : Fin 88)) (range869 z hz) (range804 z hz)

theorem range3729 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3729 (u3729 z) :=
  Interval.add (Block029.row_sound (17 : Fin 88)) (range877 z hz) (range806 z hz)

theorem range3730 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3730 (u3730 z) :=
  Interval.mul (Block029.row_sound (18 : Fin 88)) (range3728 z hz) (range3728 z hz)

theorem range3731 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3731 (u3731 z) :=
  Interval.mul (Block029.row_sound (19 : Fin 88)) (range12 z hz) (range3729 z hz)

theorem range3732 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3732 (u3732 z) :=
  Interval.mul (Block029.row_sound (20 : Fin 88)) (range3731 z hz) (range3729 z hz)

theorem range3733 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3733 (u3733 z) :=
  Interval.add (Block029.row_sound (21 : Fin 88)) (range3730 z hz) (range3732 z hz)

theorem range3734 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3734 (u3734 z) :=
  Interval.neg (Block029.row_sound (22 : Fin 88)) (range3733 z hz)

theorem range3735 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3735 (u3735 z) :=
  Interval.add (Block029.row_sound (23 : Fin 88)) (range3417 z hz) (range3734 z hz)

theorem range3736 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3736 (u3736 z) :=
  Interval.add (Block029.row_sound (24 : Fin 88)) (range869 z hz) (range1304 z hz)

theorem range3737 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3737 (u3737 z) :=
  Interval.add (Block029.row_sound (25 : Fin 88)) (range877 z hz) (range1782 z hz)

theorem range3738 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3738 (u3738 z) :=
  Interval.mul (Block029.row_sound (26 : Fin 88)) (range3736 z hz) (range3736 z hz)

theorem range3739 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3739 (u3739 z) :=
  Interval.mul (Block029.row_sound (27 : Fin 88)) (range12 z hz) (range3737 z hz)

theorem range3740 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3740 (u3740 z) :=
  Interval.mul (Block029.row_sound (28 : Fin 88)) (range3739 z hz) (range3737 z hz)

theorem range3741 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3741 (u3741 z) :=
  Interval.add (Block029.row_sound (29 : Fin 88)) (range3738 z hz) (range3740 z hz)

theorem range3742 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3742 (u3742 z) :=
  Interval.neg (Block029.row_sound (30 : Fin 88)) (range3741 z hz)

theorem range3743 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3743 (u3743 z) :=
  Interval.add (Block029.row_sound (31 : Fin 88)) (range3417 z hz) (range3742 z hz)

theorem range3744 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3744 (u3744 z) :=
  Interval.add (Block029.row_sound (32 : Fin 88)) (range869 z hz) (range1684 z hz)

theorem range3745 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3745 (u3745 z) :=
  Interval.add (Block029.row_sound (33 : Fin 88)) (range877 z hz) (range1686 z hz)

theorem range3746 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3746 (u3746 z) :=
  Interval.mul (Block029.row_sound (34 : Fin 88)) (range3744 z hz) (range3744 z hz)

theorem range3747 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3747 (u3747 z) :=
  Interval.mul (Block029.row_sound (35 : Fin 88)) (range12 z hz) (range3745 z hz)

theorem range3748 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3748 (u3748 z) :=
  Interval.mul (Block029.row_sound (36 : Fin 88)) (range3747 z hz) (range3745 z hz)

theorem range3749 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3749 (u3749 z) :=
  Interval.add (Block029.row_sound (37 : Fin 88)) (range3746 z hz) (range3748 z hz)

theorem range3750 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3750 (u3750 z) :=
  Interval.neg (Block029.row_sound (38 : Fin 88)) (range3749 z hz)

theorem range3751 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3751 (u3751 z) :=
  Interval.add (Block029.row_sound (39 : Fin 88)) (range3417 z hz) (range3750 z hz)

theorem range3752 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3752 (u3752 z) :=
  Interval.add (Block029.row_sound (40 : Fin 88)) (range903 z hz) (range878 z hz)

theorem range3753 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3753 (u3753 z) :=
  Interval.add (Block029.row_sound (41 : Fin 88)) (range911 z hz) (range880 z hz)

theorem range3754 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3754 (u3754 z) :=
  Interval.mul (Block029.row_sound (42 : Fin 88)) (range3752 z hz) (range3752 z hz)

theorem range3755 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3755 (u3755 z) :=
  Interval.mul (Block029.row_sound (43 : Fin 88)) (range12 z hz) (range3753 z hz)

theorem range3756 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3756 (u3756 z) :=
  Interval.mul (Block029.row_sound (44 : Fin 88)) (range3755 z hz) (range3753 z hz)

theorem range3757 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3757 (u3757 z) :=
  Interval.add (Block029.row_sound (45 : Fin 88)) (range3754 z hz) (range3756 z hz)

theorem range3758 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3758 (u3758 z) :=
  Interval.neg (Block029.row_sound (46 : Fin 88)) (range3757 z hz)

theorem range3759 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3759 (u3759 z) :=
  Interval.add (Block029.row_sound (47 : Fin 88)) (range3417 z hz) (range3758 z hz)

theorem range3760 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3760 (u3760 z) :=
  Interval.add (Block029.row_sound (48 : Fin 88)) (range903 z hz) (range1684 z hz)

theorem range3761 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3761 (u3761 z) :=
  Interval.add (Block029.row_sound (49 : Fin 88)) (range911 z hz) (range1686 z hz)

theorem range3762 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3762 (u3762 z) :=
  Interval.mul (Block029.row_sound (50 : Fin 88)) (range3760 z hz) (range3760 z hz)

theorem range3763 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3763 (u3763 z) :=
  Interval.mul (Block029.row_sound (51 : Fin 88)) (range12 z hz) (range3761 z hz)

theorem range3764 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3764 (u3764 z) :=
  Interval.mul (Block029.row_sound (52 : Fin 88)) (range3763 z hz) (range3761 z hz)

theorem range3765 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3765 (u3765 z) :=
  Interval.add (Block029.row_sound (53 : Fin 88)) (range3762 z hz) (range3764 z hz)

theorem range3766 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3766 (u3766 z) :=
  Interval.neg (Block029.row_sound (54 : Fin 88)) (range3765 z hz)

theorem range3767 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3767 (u3767 z) :=
  Interval.add (Block029.row_sound (55 : Fin 88)) (range3417 z hz) (range3766 z hz)

theorem range3768 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3768 (u3768 z) :=
  Interval.add (Block029.row_sound (56 : Fin 88)) (range903 z hz) (range1517 z hz)

theorem range3769 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3769 (u3769 z) :=
  Interval.add (Block029.row_sound (57 : Fin 88)) (range911 z hz) (range1573 z hz)

theorem range3770 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3770 (u3770 z) :=
  Interval.mul (Block029.row_sound (58 : Fin 88)) (range3768 z hz) (range3768 z hz)

theorem range3771 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3771 (u3771 z) :=
  Interval.mul (Block029.row_sound (59 : Fin 88)) (range12 z hz) (range3769 z hz)

theorem range3772 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3772 (u3772 z) :=
  Interval.mul (Block029.row_sound (60 : Fin 88)) (range3771 z hz) (range3769 z hz)

theorem range3773 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3773 (u3773 z) :=
  Interval.add (Block029.row_sound (61 : Fin 88)) (range3770 z hz) (range3772 z hz)

theorem range3774 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3774 (u3774 z) :=
  Interval.neg (Block029.row_sound (62 : Fin 88)) (range3773 z hz)

theorem range3775 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3775 (u3775 z) :=
  Interval.add (Block029.row_sound (63 : Fin 88)) (range3417 z hz) (range3774 z hz)

theorem range3776 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3776 (u3776 z) :=
  Interval.add (Block029.row_sound (64 : Fin 88)) (range936 z hz) (range878 z hz)

theorem range3777 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3777 (u3777 z) :=
  Interval.add (Block029.row_sound (65 : Fin 88)) (range944 z hz) (range880 z hz)

theorem range3778 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3778 (u3778 z) :=
  Interval.mul (Block029.row_sound (66 : Fin 88)) (range3776 z hz) (range3776 z hz)

theorem range3779 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3779 (u3779 z) :=
  Interval.mul (Block029.row_sound (67 : Fin 88)) (range12 z hz) (range3777 z hz)

theorem range3780 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3780 (u3780 z) :=
  Interval.mul (Block029.row_sound (68 : Fin 88)) (range3779 z hz) (range3777 z hz)

theorem range3781 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3781 (u3781 z) :=
  Interval.add (Block029.row_sound (69 : Fin 88)) (range3778 z hz) (range3780 z hz)

theorem range3782 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3782 (u3782 z) :=
  Interval.neg (Block029.row_sound (70 : Fin 88)) (range3781 z hz)

theorem range3783 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3783 (u3783 z) :=
  Interval.add (Block029.row_sound (71 : Fin 88)) (range3417 z hz) (range3782 z hz)

theorem range3784 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3784 (u3784 z) :=
  Interval.add (Block029.row_sound (72 : Fin 88)) (range936 z hz) (range1517 z hz)

theorem range3785 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3785 (u3785 z) :=
  Interval.add (Block029.row_sound (73 : Fin 88)) (range944 z hz) (range1519 z hz)

theorem range3786 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3786 (u3786 z) :=
  Interval.mul (Block029.row_sound (74 : Fin 88)) (range3784 z hz) (range3784 z hz)

theorem range3787 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3787 (u3787 z) :=
  Interval.mul (Block029.row_sound (75 : Fin 88)) (range12 z hz) (range3785 z hz)

theorem range3788 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3788 (u3788 z) :=
  Interval.mul (Block029.row_sound (76 : Fin 88)) (range3787 z hz) (range3785 z hz)

theorem range3789 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3789 (u3789 z) :=
  Interval.add (Block029.row_sound (77 : Fin 88)) (range3786 z hz) (range3788 z hz)

theorem range3790 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3790 (u3790 z) :=
  Interval.neg (Block029.row_sound (78 : Fin 88)) (range3789 z hz)

theorem range3791 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3791 (u3791 z) :=
  Interval.add (Block029.row_sound (79 : Fin 88)) (range3417 z hz) (range3790 z hz)

theorem range3792 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3792 (u3792 z) :=
  Interval.add (Block029.row_sound (80 : Fin 88)) (range936 z hz) (range1417 z hz)

theorem range3793 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3793 (u3793 z) :=
  Interval.add (Block029.row_sound (81 : Fin 88)) (range944 z hz) (range1419 z hz)

theorem range3794 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3794 (u3794 z) :=
  Interval.mul (Block029.row_sound (82 : Fin 88)) (range3792 z hz) (range3792 z hz)

theorem range3795 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3795 (u3795 z) :=
  Interval.mul (Block029.row_sound (83 : Fin 88)) (range12 z hz) (range3793 z hz)

theorem range3796 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3796 (u3796 z) :=
  Interval.mul (Block029.row_sound (84 : Fin 88)) (range3795 z hz) (range3793 z hz)

theorem range3797 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3797 (u3797 z) :=
  Interval.add (Block029.row_sound (85 : Fin 88)) (range3794 z hz) (range3796 z hz)

theorem range3798 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3798 (u3798 z) :=
  Interval.neg (Block029.row_sound (86 : Fin 88)) (range3797 z hz)

theorem range3799 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3799 (u3799 z) :=
  Interval.add (Block029.row_sound (87 : Fin 88)) (range3417 z hz) (range3798 z hz)

end DiskCovering.N27.Upper.Circuit
