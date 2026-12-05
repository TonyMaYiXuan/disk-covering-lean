module

public import DiskCovering.N27.Upper.Ranges.Block020
meta import DiskCovering.N27.Upper.Ranges.Block020
public import DiskCovering.N27.Upper.RangeData.Block021
meta import DiskCovering.N27.Upper.RangeData.Block021

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block021

def rows : Array IntervalCheckRow.Row := #[
  .add b2685 b2687 b2688,
  .add b189 b576 b2689,
  .neg b119 b2690,
  .add b193 b2690 b2691,
  .add b110 b2690 b2692,
  .mul b2689 b2692 b2693,
  .mul b2691 b577 b2694,
  .neg b2694 b2695,
  .add b2693 b2695 b2696,
  .add b210 b576 b2697,
  .add b213 b2690 b2698,
  .mul b2697 b2691 b2699,
  .mul b2698 b2689 b2700,
  .neg b2700 b2701,
  .add b2699 b2701 b2702,
  .mul b2697 b2692 b2703,
  .mul b2698 b577 b2704,
  .neg b2704 b2705,
  .add b2703 b2705 b2706,
  .add b105 b1684 b2707,
  .add b110 b1686 b2708,
  .mul b1685 b2708 b2709,
  .mul b1688 b2707 b2710,
  .neg b2710 b2711,
  .add b2709 b2711 b2712,
  .add b262 b1782 b2713,
  .mul b1658 b2660 b2714,
  .mul b2713 b1308 b2715,
  .neg b2715 b2716,
  .add b2714 b2716 b2717,
  .add b143 b1782 b2718,
  .mul b1658 b2718 b2719,
  .mul b2713 b2240 b2720,
  .neg b2720 b2721,
  .add b2719 b2721 b2722,
  .add b143 b1177 b2723,
  .mul b1185 b2723 b2724,
  .mul b1260 b2230 b2725,
  .neg b2725 b2726,
  .add b2724 b2726 b2727,
  .add b143 b1080 b2728,
  .mul b1198 b2728 b2729,
  .mul b1673 b2224 b2730,
  .neg b2730 b2731,
  .add b2729 b2731 b2732,
  .mul b2323 b1673 b2733,
  .mul b2670 b1198 b2734,
  .neg b2734 b2735,
  .add b2733 b2735 b2736,
  .mul b2323 b2728 b2737,
  .mul b2670 b2224 b2738,
  .neg b2738 b2739,
  .add b2737 b2739 b2740,
  .add b189 b450 b2741,
  .add b193 b452 b2742,
  .add b138 b450 b2743,
  .add b143 b452 b2744,
  .mul b2741 b2744 b2745,
  .mul b2742 b2743 b2746,
  .neg b2746 b2747,
  .add b2745 b2747 b2748,
  .mul b1741 b2713 b2749,
  .mul b1784 b1658 b2750,
  .neg b2750 b2751,
  .add b2749 b2751 b2752,
  .mul b1741 b2718 b2753,
  .mul b1784 b2240 b2754,
  .neg b2754 b2755,
  .add b2753 b2755 b2756,
  .add b258 b1805 b2757,
  .add b262 b1807 b2758,
  .add b138 b1805 b2759,
  .add b143 b1807 b2760,
  .mul b2757 b2760 b2761,
  .mul b2758 b2759 b2762,
  .neg b2762 b2763,
  .add b2761 b2763 b2764,
  .add b250 b1805 b2765,
  .add b254 b1807 b2766,
  .mul b2765 b2758 b2767,
  .mul b2766 b2757 b2768,
  .neg b2768 b2769,
  .add b2767 b2769 b2770,
  .add b162 b1805 b2771,
  .add b163 b1807 b2772,
  .mul b2765 b2772 b2773,
  .mul b2766 b2771 b2774,
  .neg b2774 b2775,
  .add b2773 b2775 b2776,
  .add b162 b1131 b2777,
  .add b163 b1161 b2778,
  .mul b1135 b2778 b2779,
  .mul b1162 b2777 b2780,
  .neg b2780 b2781,
  .add b2779 b2781 b2782,
  .add b162 b1111 b2783,
  .add b163 b1177 b2784,
  .mul b1753 b2784 b2785,
  .mul b1754 b2783 b2786,
  .neg b2786 b2787,
  .add b2785 b2787 b2788,
  .mul b2230 b1754 b2789,
  .mul b2723 b1753 b2790,
  .neg b2790 b2791,
  .add b2789 b2791 b2792,
  .mul b2230 b2784 b2793,
  .mul b2723 b2783 b2794,
  .neg b2794 b2795,
  .add b2793 b2795 b2796,
  .add b181 b613 b2797,
  .neg b143 b2798,
  .add b198 b2798 b2799,
  .add b162 b613 b2800,
  .add b163 b2798 b2801,
  .mul b2797 b2801 b2802,
  .mul b2799 b2800 b2803,
  .neg b2803 b2804,
  .add b2802 b2804 b2805,
  .add b193 b2798 b2806,
  .mul b617 b2799 b2807,
  .mul b2806 b2797 b2808,
  .neg b2808 b2809,
  .add b2807 b2809 b2810,
  .mul b617 b2801 b2811,
  .mul b2806 b2800 b2812,
  .neg b2812 b2813,
  .add b2811 b2813 b2814,
  .add b162 b1304 b2815]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block021

theorem range2688 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2688 (u2688 z) :=
  Interval.add (Block021.row_sound (0 : Fin 128)) (range2685 z hz) (range2687 z hz)

theorem range2689 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2689 (u2689 z) :=
  Interval.add (Block021.row_sound (1 : Fin 128)) (range189 z hz) (range576 z hz)

theorem range2690 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2690 (u2690 z) :=
  Interval.neg (Block021.row_sound (2 : Fin 128)) (range119 z hz)

theorem range2691 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2691 (u2691 z) :=
  Interval.add (Block021.row_sound (3 : Fin 128)) (range193 z hz) (range2690 z hz)

theorem range2692 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2692 (u2692 z) :=
  Interval.add (Block021.row_sound (4 : Fin 128)) (range110 z hz) (range2690 z hz)

theorem range2693 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2693 (u2693 z) :=
  Interval.mul (Block021.row_sound (5 : Fin 128)) (range2689 z hz) (range2692 z hz)

theorem range2694 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2694 (u2694 z) :=
  Interval.mul (Block021.row_sound (6 : Fin 128)) (range2691 z hz) (range577 z hz)

theorem range2695 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2695 (u2695 z) :=
  Interval.neg (Block021.row_sound (7 : Fin 128)) (range2694 z hz)

theorem range2696 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2696 (u2696 z) :=
  Interval.add (Block021.row_sound (8 : Fin 128)) (range2693 z hz) (range2695 z hz)

theorem range2697 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2697 (u2697 z) :=
  Interval.add (Block021.row_sound (9 : Fin 128)) (range210 z hz) (range576 z hz)

theorem range2698 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2698 (u2698 z) :=
  Interval.add (Block021.row_sound (10 : Fin 128)) (range213 z hz) (range2690 z hz)

theorem range2699 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2699 (u2699 z) :=
  Interval.mul (Block021.row_sound (11 : Fin 128)) (range2697 z hz) (range2691 z hz)

theorem range2700 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2700 (u2700 z) :=
  Interval.mul (Block021.row_sound (12 : Fin 128)) (range2698 z hz) (range2689 z hz)

theorem range2701 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2701 (u2701 z) :=
  Interval.neg (Block021.row_sound (13 : Fin 128)) (range2700 z hz)

theorem range2702 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2702 (u2702 z) :=
  Interval.add (Block021.row_sound (14 : Fin 128)) (range2699 z hz) (range2701 z hz)

theorem range2703 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2703 (u2703 z) :=
  Interval.mul (Block021.row_sound (15 : Fin 128)) (range2697 z hz) (range2692 z hz)

theorem range2704 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2704 (u2704 z) :=
  Interval.mul (Block021.row_sound (16 : Fin 128)) (range2698 z hz) (range577 z hz)

theorem range2705 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2705 (u2705 z) :=
  Interval.neg (Block021.row_sound (17 : Fin 128)) (range2704 z hz)

theorem range2706 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2706 (u2706 z) :=
  Interval.add (Block021.row_sound (18 : Fin 128)) (range2703 z hz) (range2705 z hz)

theorem range2707 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2707 (u2707 z) :=
  Interval.add (Block021.row_sound (19 : Fin 128)) (range105 z hz) (range1684 z hz)

theorem range2708 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2708 (u2708 z) :=
  Interval.add (Block021.row_sound (20 : Fin 128)) (range110 z hz) (range1686 z hz)

theorem range2709 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2709 (u2709 z) :=
  Interval.mul (Block021.row_sound (21 : Fin 128)) (range1685 z hz) (range2708 z hz)

theorem range2710 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2710 (u2710 z) :=
  Interval.mul (Block021.row_sound (22 : Fin 128)) (range1688 z hz) (range2707 z hz)

theorem range2711 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2711 (u2711 z) :=
  Interval.neg (Block021.row_sound (23 : Fin 128)) (range2710 z hz)

theorem range2712 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2712 (u2712 z) :=
  Interval.add (Block021.row_sound (24 : Fin 128)) (range2709 z hz) (range2711 z hz)

theorem range2713 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2713 (u2713 z) :=
  Interval.add (Block021.row_sound (25 : Fin 128)) (range262 z hz) (range1782 z hz)

theorem range2714 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2714 (u2714 z) :=
  Interval.mul (Block021.row_sound (26 : Fin 128)) (range1658 z hz) (range2660 z hz)

theorem range2715 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2715 (u2715 z) :=
  Interval.mul (Block021.row_sound (27 : Fin 128)) (range2713 z hz) (range1308 z hz)

theorem range2716 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2716 (u2716 z) :=
  Interval.neg (Block021.row_sound (28 : Fin 128)) (range2715 z hz)

theorem range2717 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2717 (u2717 z) :=
  Interval.add (Block021.row_sound (29 : Fin 128)) (range2714 z hz) (range2716 z hz)

theorem range2718 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2718 (u2718 z) :=
  Interval.add (Block021.row_sound (30 : Fin 128)) (range143 z hz) (range1782 z hz)

theorem range2719 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2719 (u2719 z) :=
  Interval.mul (Block021.row_sound (31 : Fin 128)) (range1658 z hz) (range2718 z hz)

theorem range2720 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2720 (u2720 z) :=
  Interval.mul (Block021.row_sound (32 : Fin 128)) (range2713 z hz) (range2240 z hz)

theorem range2721 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2721 (u2721 z) :=
  Interval.neg (Block021.row_sound (33 : Fin 128)) (range2720 z hz)

theorem range2722 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2722 (u2722 z) :=
  Interval.add (Block021.row_sound (34 : Fin 128)) (range2719 z hz) (range2721 z hz)

theorem range2723 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2723 (u2723 z) :=
  Interval.add (Block021.row_sound (35 : Fin 128)) (range143 z hz) (range1177 z hz)

theorem range2724 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2724 (u2724 z) :=
  Interval.mul (Block021.row_sound (36 : Fin 128)) (range1185 z hz) (range2723 z hz)

theorem range2725 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2725 (u2725 z) :=
  Interval.mul (Block021.row_sound (37 : Fin 128)) (range1260 z hz) (range2230 z hz)

theorem range2726 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2726 (u2726 z) :=
  Interval.neg (Block021.row_sound (38 : Fin 128)) (range2725 z hz)

theorem range2727 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2727 (u2727 z) :=
  Interval.add (Block021.row_sound (39 : Fin 128)) (range2724 z hz) (range2726 z hz)

theorem range2728 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2728 (u2728 z) :=
  Interval.add (Block021.row_sound (40 : Fin 128)) (range143 z hz) (range1080 z hz)

theorem range2729 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2729 (u2729 z) :=
  Interval.mul (Block021.row_sound (41 : Fin 128)) (range1198 z hz) (range2728 z hz)

theorem range2730 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2730 (u2730 z) :=
  Interval.mul (Block021.row_sound (42 : Fin 128)) (range1673 z hz) (range2224 z hz)

theorem range2731 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2731 (u2731 z) :=
  Interval.neg (Block021.row_sound (43 : Fin 128)) (range2730 z hz)

theorem range2732 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2732 (u2732 z) :=
  Interval.add (Block021.row_sound (44 : Fin 128)) (range2729 z hz) (range2731 z hz)

theorem range2733 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2733 (u2733 z) :=
  Interval.mul (Block021.row_sound (45 : Fin 128)) (range2323 z hz) (range1673 z hz)

theorem range2734 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2734 (u2734 z) :=
  Interval.mul (Block021.row_sound (46 : Fin 128)) (range2670 z hz) (range1198 z hz)

theorem range2735 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2735 (u2735 z) :=
  Interval.neg (Block021.row_sound (47 : Fin 128)) (range2734 z hz)

theorem range2736 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2736 (u2736 z) :=
  Interval.add (Block021.row_sound (48 : Fin 128)) (range2733 z hz) (range2735 z hz)

theorem range2737 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2737 (u2737 z) :=
  Interval.mul (Block021.row_sound (49 : Fin 128)) (range2323 z hz) (range2728 z hz)

theorem range2738 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2738 (u2738 z) :=
  Interval.mul (Block021.row_sound (50 : Fin 128)) (range2670 z hz) (range2224 z hz)

theorem range2739 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2739 (u2739 z) :=
  Interval.neg (Block021.row_sound (51 : Fin 128)) (range2738 z hz)

theorem range2740 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2740 (u2740 z) :=
  Interval.add (Block021.row_sound (52 : Fin 128)) (range2737 z hz) (range2739 z hz)

theorem range2741 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2741 (u2741 z) :=
  Interval.add (Block021.row_sound (53 : Fin 128)) (range189 z hz) (range450 z hz)

theorem range2742 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2742 (u2742 z) :=
  Interval.add (Block021.row_sound (54 : Fin 128)) (range193 z hz) (range452 z hz)

theorem range2743 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2743 (u2743 z) :=
  Interval.add (Block021.row_sound (55 : Fin 128)) (range138 z hz) (range450 z hz)

theorem range2744 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2744 (u2744 z) :=
  Interval.add (Block021.row_sound (56 : Fin 128)) (range143 z hz) (range452 z hz)

theorem range2745 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2745 (u2745 z) :=
  Interval.mul (Block021.row_sound (57 : Fin 128)) (range2741 z hz) (range2744 z hz)

theorem range2746 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2746 (u2746 z) :=
  Interval.mul (Block021.row_sound (58 : Fin 128)) (range2742 z hz) (range2743 z hz)

theorem range2747 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2747 (u2747 z) :=
  Interval.neg (Block021.row_sound (59 : Fin 128)) (range2746 z hz)

theorem range2748 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2748 (u2748 z) :=
  Interval.add (Block021.row_sound (60 : Fin 128)) (range2745 z hz) (range2747 z hz)

theorem range2749 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2749 (u2749 z) :=
  Interval.mul (Block021.row_sound (61 : Fin 128)) (range1741 z hz) (range2713 z hz)

theorem range2750 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2750 (u2750 z) :=
  Interval.mul (Block021.row_sound (62 : Fin 128)) (range1784 z hz) (range1658 z hz)

theorem range2751 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2751 (u2751 z) :=
  Interval.neg (Block021.row_sound (63 : Fin 128)) (range2750 z hz)

theorem range2752 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2752 (u2752 z) :=
  Interval.add (Block021.row_sound (64 : Fin 128)) (range2749 z hz) (range2751 z hz)

theorem range2753 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2753 (u2753 z) :=
  Interval.mul (Block021.row_sound (65 : Fin 128)) (range1741 z hz) (range2718 z hz)

theorem range2754 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2754 (u2754 z) :=
  Interval.mul (Block021.row_sound (66 : Fin 128)) (range1784 z hz) (range2240 z hz)

theorem range2755 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2755 (u2755 z) :=
  Interval.neg (Block021.row_sound (67 : Fin 128)) (range2754 z hz)

theorem range2756 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2756 (u2756 z) :=
  Interval.add (Block021.row_sound (68 : Fin 128)) (range2753 z hz) (range2755 z hz)

theorem range2757 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2757 (u2757 z) :=
  Interval.add (Block021.row_sound (69 : Fin 128)) (range258 z hz) (range1805 z hz)

theorem range2758 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2758 (u2758 z) :=
  Interval.add (Block021.row_sound (70 : Fin 128)) (range262 z hz) (range1807 z hz)

theorem range2759 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2759 (u2759 z) :=
  Interval.add (Block021.row_sound (71 : Fin 128)) (range138 z hz) (range1805 z hz)

theorem range2760 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2760 (u2760 z) :=
  Interval.add (Block021.row_sound (72 : Fin 128)) (range143 z hz) (range1807 z hz)

theorem range2761 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2761 (u2761 z) :=
  Interval.mul (Block021.row_sound (73 : Fin 128)) (range2757 z hz) (range2760 z hz)

theorem range2762 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2762 (u2762 z) :=
  Interval.mul (Block021.row_sound (74 : Fin 128)) (range2758 z hz) (range2759 z hz)

theorem range2763 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2763 (u2763 z) :=
  Interval.neg (Block021.row_sound (75 : Fin 128)) (range2762 z hz)

theorem range2764 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2764 (u2764 z) :=
  Interval.add (Block021.row_sound (76 : Fin 128)) (range2761 z hz) (range2763 z hz)

theorem range2765 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2765 (u2765 z) :=
  Interval.add (Block021.row_sound (77 : Fin 128)) (range250 z hz) (range1805 z hz)

theorem range2766 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2766 (u2766 z) :=
  Interval.add (Block021.row_sound (78 : Fin 128)) (range254 z hz) (range1807 z hz)

theorem range2767 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2767 (u2767 z) :=
  Interval.mul (Block021.row_sound (79 : Fin 128)) (range2765 z hz) (range2758 z hz)

theorem range2768 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2768 (u2768 z) :=
  Interval.mul (Block021.row_sound (80 : Fin 128)) (range2766 z hz) (range2757 z hz)

theorem range2769 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2769 (u2769 z) :=
  Interval.neg (Block021.row_sound (81 : Fin 128)) (range2768 z hz)

theorem range2770 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2770 (u2770 z) :=
  Interval.add (Block021.row_sound (82 : Fin 128)) (range2767 z hz) (range2769 z hz)

theorem range2771 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2771 (u2771 z) :=
  Interval.add (Block021.row_sound (83 : Fin 128)) (range162 z hz) (range1805 z hz)

theorem range2772 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2772 (u2772 z) :=
  Interval.add (Block021.row_sound (84 : Fin 128)) (range163 z hz) (range1807 z hz)

theorem range2773 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2773 (u2773 z) :=
  Interval.mul (Block021.row_sound (85 : Fin 128)) (range2765 z hz) (range2772 z hz)

theorem range2774 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2774 (u2774 z) :=
  Interval.mul (Block021.row_sound (86 : Fin 128)) (range2766 z hz) (range2771 z hz)

theorem range2775 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2775 (u2775 z) :=
  Interval.neg (Block021.row_sound (87 : Fin 128)) (range2774 z hz)

theorem range2776 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2776 (u2776 z) :=
  Interval.add (Block021.row_sound (88 : Fin 128)) (range2773 z hz) (range2775 z hz)

theorem range2777 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2777 (u2777 z) :=
  Interval.add (Block021.row_sound (89 : Fin 128)) (range162 z hz) (range1131 z hz)

theorem range2778 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2778 (u2778 z) :=
  Interval.add (Block021.row_sound (90 : Fin 128)) (range163 z hz) (range1161 z hz)

theorem range2779 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2779 (u2779 z) :=
  Interval.mul (Block021.row_sound (91 : Fin 128)) (range1135 z hz) (range2778 z hz)

theorem range2780 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2780 (u2780 z) :=
  Interval.mul (Block021.row_sound (92 : Fin 128)) (range1162 z hz) (range2777 z hz)

theorem range2781 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2781 (u2781 z) :=
  Interval.neg (Block021.row_sound (93 : Fin 128)) (range2780 z hz)

theorem range2782 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2782 (u2782 z) :=
  Interval.add (Block021.row_sound (94 : Fin 128)) (range2779 z hz) (range2781 z hz)

theorem range2783 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2783 (u2783 z) :=
  Interval.add (Block021.row_sound (95 : Fin 128)) (range162 z hz) (range1111 z hz)

theorem range2784 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2784 (u2784 z) :=
  Interval.add (Block021.row_sound (96 : Fin 128)) (range163 z hz) (range1177 z hz)

theorem range2785 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2785 (u2785 z) :=
  Interval.mul (Block021.row_sound (97 : Fin 128)) (range1753 z hz) (range2784 z hz)

theorem range2786 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2786 (u2786 z) :=
  Interval.mul (Block021.row_sound (98 : Fin 128)) (range1754 z hz) (range2783 z hz)

theorem range2787 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2787 (u2787 z) :=
  Interval.neg (Block021.row_sound (99 : Fin 128)) (range2786 z hz)

theorem range2788 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2788 (u2788 z) :=
  Interval.add (Block021.row_sound (100 : Fin 128)) (range2785 z hz) (range2787 z hz)

theorem range2789 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2789 (u2789 z) :=
  Interval.mul (Block021.row_sound (101 : Fin 128)) (range2230 z hz) (range1754 z hz)

theorem range2790 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2790 (u2790 z) :=
  Interval.mul (Block021.row_sound (102 : Fin 128)) (range2723 z hz) (range1753 z hz)

theorem range2791 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2791 (u2791 z) :=
  Interval.neg (Block021.row_sound (103 : Fin 128)) (range2790 z hz)

theorem range2792 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2792 (u2792 z) :=
  Interval.add (Block021.row_sound (104 : Fin 128)) (range2789 z hz) (range2791 z hz)

theorem range2793 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2793 (u2793 z) :=
  Interval.mul (Block021.row_sound (105 : Fin 128)) (range2230 z hz) (range2784 z hz)

theorem range2794 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2794 (u2794 z) :=
  Interval.mul (Block021.row_sound (106 : Fin 128)) (range2723 z hz) (range2783 z hz)

theorem range2795 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2795 (u2795 z) :=
  Interval.neg (Block021.row_sound (107 : Fin 128)) (range2794 z hz)

theorem range2796 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2796 (u2796 z) :=
  Interval.add (Block021.row_sound (108 : Fin 128)) (range2793 z hz) (range2795 z hz)

theorem range2797 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2797 (u2797 z) :=
  Interval.add (Block021.row_sound (109 : Fin 128)) (range181 z hz) (range613 z hz)

theorem range2798 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2798 (u2798 z) :=
  Interval.neg (Block021.row_sound (110 : Fin 128)) (range143 z hz)

theorem range2799 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2799 (u2799 z) :=
  Interval.add (Block021.row_sound (111 : Fin 128)) (range198 z hz) (range2798 z hz)

theorem range2800 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2800 (u2800 z) :=
  Interval.add (Block021.row_sound (112 : Fin 128)) (range162 z hz) (range613 z hz)

theorem range2801 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2801 (u2801 z) :=
  Interval.add (Block021.row_sound (113 : Fin 128)) (range163 z hz) (range2798 z hz)

theorem range2802 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2802 (u2802 z) :=
  Interval.mul (Block021.row_sound (114 : Fin 128)) (range2797 z hz) (range2801 z hz)

theorem range2803 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2803 (u2803 z) :=
  Interval.mul (Block021.row_sound (115 : Fin 128)) (range2799 z hz) (range2800 z hz)

theorem range2804 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2804 (u2804 z) :=
  Interval.neg (Block021.row_sound (116 : Fin 128)) (range2803 z hz)

theorem range2805 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2805 (u2805 z) :=
  Interval.add (Block021.row_sound (117 : Fin 128)) (range2802 z hz) (range2804 z hz)

theorem range2806 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2806 (u2806 z) :=
  Interval.add (Block021.row_sound (118 : Fin 128)) (range193 z hz) (range2798 z hz)

theorem range2807 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2807 (u2807 z) :=
  Interval.mul (Block021.row_sound (119 : Fin 128)) (range617 z hz) (range2799 z hz)

theorem range2808 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2808 (u2808 z) :=
  Interval.mul (Block021.row_sound (120 : Fin 128)) (range2806 z hz) (range2797 z hz)

theorem range2809 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2809 (u2809 z) :=
  Interval.neg (Block021.row_sound (121 : Fin 128)) (range2808 z hz)

theorem range2810 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2810 (u2810 z) :=
  Interval.add (Block021.row_sound (122 : Fin 128)) (range2807 z hz) (range2809 z hz)

theorem range2811 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2811 (u2811 z) :=
  Interval.mul (Block021.row_sound (123 : Fin 128)) (range617 z hz) (range2801 z hz)

theorem range2812 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2812 (u2812 z) :=
  Interval.mul (Block021.row_sound (124 : Fin 128)) (range2806 z hz) (range2800 z hz)

theorem range2813 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2813 (u2813 z) :=
  Interval.neg (Block021.row_sound (125 : Fin 128)) (range2812 z hz)

theorem range2814 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2814 (u2814 z) :=
  Interval.add (Block021.row_sound (126 : Fin 128)) (range2811 z hz) (range2813 z hz)

theorem range2815 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2815 (u2815 z) :=
  Interval.add (Block021.row_sound (127 : Fin 128)) (range162 z hz) (range1304 z hz)

end DiskCovering.N27.Upper.Circuit
