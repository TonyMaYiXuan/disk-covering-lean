module

public import DiskCovering.N27.Upper.Ranges.Block019
meta import DiskCovering.N27.Upper.Ranges.Block019
public import DiskCovering.N27.Upper.RangeData.Block020
meta import DiskCovering.N27.Upper.RangeData.Block020

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block020

def rows : Array IntervalCheckRow.Row := #[
  .add b200 b536 b2560,
  .add b136 b536 b2561,
  .mul b538 b2561 b2562,
  .mul b2560 b535 b2563,
  .neg b2563 b2564,
  .add b2562 b2564 b2565,
  .mul b1685 b2520 b2566,
  .mul b1688 b2519 b2567,
  .neg b2567 b2568,
  .add b2566 b2568 b2569,
  .mul b1685 b2528 b2570,
  .mul b1688 b2527 b2571,
  .neg b2571 b2572,
  .add b2570 b2572 b2573,
  .add b280 b1782 b2574,
  .add b132 b1304 b2575,
  .add b136 b1782 b2576,
  .mul b1305 b2576 b2577,
  .mul b2574 b2575 b2578,
  .neg b2578 b2579,
  .add b2577 b2579 b2580,
  .add b276 b1782 b2581,
  .mul b1387 b2574 b2582,
  .mul b2581 b1305 b2583,
  .neg b2583 b2584,
  .add b2582 b2584 b2585,
  .mul b1387 b2576 b2586,
  .mul b2581 b2575 b2587,
  .neg b2587 b2588,
  .add b2586 b2588 b2589,
  .add b132 b1055 b2590,
  .add b136 b1057 b2591,
  .mul b1288 b2591 b2592,
  .mul b1289 b2590 b2593,
  .neg b2593 b2594,
  .add b2592 b2594 b2595,
  .add b189 b500 b2596,
  .add b193 b502 b2597,
  .add b273 b500 b2598,
  .add b276 b502 b2599,
  .mul b2596 b2599 b2600,
  .mul b2597 b2598 b2601,
  .neg b2601 b2602,
  .add b2600 b2602 b2603,
  .add b113 b500 b2604,
  .add b119 b502 b2605,
  .mul b2596 b2605 b2606,
  .mul b2597 b2604 b2607,
  .neg b2607 b2608,
  .add b2606 b2608 b2609,
  .add b113 b1304 b2610,
  .add b119 b1782 b2611,
  .mul b1387 b2611 b2612,
  .mul b2581 b2610 b2613,
  .neg b2613 b2614,
  .add b2612 b2614 b2615,
  .add b113 b1055 b2616,
  .add b119 b1057 b2617,
  .mul b2590 b2617 b2618,
  .mul b2591 b2616 b2619,
  .neg b2619 b2620,
  .add b2618 b2620 b2621,
  .mul b1288 b2617 b2622,
  .mul b1289 b2616 b2623,
  .neg b2623 b2624,
  .add b2622 b2624 b2625,
  .add b119 b1032 b2626,
  .mul b2433 b2626 b2627,
  .mul b2533 b2371 b2628,
  .neg b2628 b2629,
  .add b2627 b2629 b2630,
  .add b210 b500 b2631,
  .add b213 b502 b2632,
  .mul b2631 b2597 b2633,
  .mul b2632 b2596 b2634,
  .neg b2634 b2635,
  .add b2633 b2635 b2636,
  .mul b2631 b2605 b2637,
  .mul b2632 b2604 b2638,
  .neg b2638 b2639,
  .add b2637 b2639 b2640,
  .add b113 b1684 b2641,
  .add b119 b1686 b2642,
  .mul b1685 b2642 b2643,
  .mul b1688 b2641 b2644,
  .neg b2644 b2645,
  .add b2643 b2645 b2646,
  .mul b504 b2632 b2647,
  .mul b505 b2631 b2648,
  .neg b2648 b2649,
  .add b2647 b2649 b2650,
  .mul b504 b2605 b2651,
  .mul b505 b2604 b2652,
  .neg b2652 b2653,
  .add b2651 b2653 b2654,
  .add b119 b1573 b2655,
  .mul b1581 b2655 b2656,
  .mul b1582 b2365 b2657,
  .neg b2657 b2658,
  .add b2656 b2658 b2659,
  .add b270 b1782 b2660,
  .mul b1308 b2581 b2661,
  .mul b2660 b1387 b2662,
  .neg b2662 b2663,
  .add b2661 b2663 b2664,
  .add b110 b1782 b2665,
  .mul b1308 b2665 b2666,
  .mul b2660 b2353 b2667,
  .neg b2667 b2668,
  .add b2666 b2668 b2669,
  .add b110 b1080 b2670,
  .mul b1049 b2670 b2671,
  .mul b1273 b2323 b2672,
  .neg b2672 b2673,
  .add b2671 b2673 b2674,
  .add b105 b1055 b2675,
  .add b110 b1057 b2676,
  .mul b1282 b2676 b2677,
  .mul b1695 b2675 b2678,
  .neg b2678 b2679,
  .add b2677 b2679 b2680,
  .mul b2616 b1695 b2681,
  .mul b2617 b1282 b2682,
  .neg b2682 b2683,
  .add b2681 b2683 b2684,
  .mul b2616 b2676 b2685,
  .mul b2617 b2675 b2686,
  .neg b2686 b2687]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block020

theorem range2560 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2560 (u2560 z) :=
  Interval.add (Block020.row_sound (0 : Fin 128)) (range200 z hz) (range536 z hz)

theorem range2561 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2561 (u2561 z) :=
  Interval.add (Block020.row_sound (1 : Fin 128)) (range136 z hz) (range536 z hz)

theorem range2562 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2562 (u2562 z) :=
  Interval.mul (Block020.row_sound (2 : Fin 128)) (range538 z hz) (range2561 z hz)

theorem range2563 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2563 (u2563 z) :=
  Interval.mul (Block020.row_sound (3 : Fin 128)) (range2560 z hz) (range535 z hz)

theorem range2564 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2564 (u2564 z) :=
  Interval.neg (Block020.row_sound (4 : Fin 128)) (range2563 z hz)

theorem range2565 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2565 (u2565 z) :=
  Interval.add (Block020.row_sound (5 : Fin 128)) (range2562 z hz) (range2564 z hz)

theorem range2566 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2566 (u2566 z) :=
  Interval.mul (Block020.row_sound (6 : Fin 128)) (range1685 z hz) (range2520 z hz)

theorem range2567 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2567 (u2567 z) :=
  Interval.mul (Block020.row_sound (7 : Fin 128)) (range1688 z hz) (range2519 z hz)

theorem range2568 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2568 (u2568 z) :=
  Interval.neg (Block020.row_sound (8 : Fin 128)) (range2567 z hz)

theorem range2569 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2569 (u2569 z) :=
  Interval.add (Block020.row_sound (9 : Fin 128)) (range2566 z hz) (range2568 z hz)

theorem range2570 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2570 (u2570 z) :=
  Interval.mul (Block020.row_sound (10 : Fin 128)) (range1685 z hz) (range2528 z hz)

theorem range2571 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2571 (u2571 z) :=
  Interval.mul (Block020.row_sound (11 : Fin 128)) (range1688 z hz) (range2527 z hz)

theorem range2572 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2572 (u2572 z) :=
  Interval.neg (Block020.row_sound (12 : Fin 128)) (range2571 z hz)

theorem range2573 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2573 (u2573 z) :=
  Interval.add (Block020.row_sound (13 : Fin 128)) (range2570 z hz) (range2572 z hz)

theorem range2574 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2574 (u2574 z) :=
  Interval.add (Block020.row_sound (14 : Fin 128)) (range280 z hz) (range1782 z hz)

theorem range2575 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2575 (u2575 z) :=
  Interval.add (Block020.row_sound (15 : Fin 128)) (range132 z hz) (range1304 z hz)

theorem range2576 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2576 (u2576 z) :=
  Interval.add (Block020.row_sound (16 : Fin 128)) (range136 z hz) (range1782 z hz)

theorem range2577 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2577 (u2577 z) :=
  Interval.mul (Block020.row_sound (17 : Fin 128)) (range1305 z hz) (range2576 z hz)

theorem range2578 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2578 (u2578 z) :=
  Interval.mul (Block020.row_sound (18 : Fin 128)) (range2574 z hz) (range2575 z hz)

theorem range2579 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2579 (u2579 z) :=
  Interval.neg (Block020.row_sound (19 : Fin 128)) (range2578 z hz)

theorem range2580 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2580 (u2580 z) :=
  Interval.add (Block020.row_sound (20 : Fin 128)) (range2577 z hz) (range2579 z hz)

theorem range2581 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2581 (u2581 z) :=
  Interval.add (Block020.row_sound (21 : Fin 128)) (range276 z hz) (range1782 z hz)

theorem range2582 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2582 (u2582 z) :=
  Interval.mul (Block020.row_sound (22 : Fin 128)) (range1387 z hz) (range2574 z hz)

theorem range2583 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2583 (u2583 z) :=
  Interval.mul (Block020.row_sound (23 : Fin 128)) (range2581 z hz) (range1305 z hz)

theorem range2584 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2584 (u2584 z) :=
  Interval.neg (Block020.row_sound (24 : Fin 128)) (range2583 z hz)

theorem range2585 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2585 (u2585 z) :=
  Interval.add (Block020.row_sound (25 : Fin 128)) (range2582 z hz) (range2584 z hz)

theorem range2586 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2586 (u2586 z) :=
  Interval.mul (Block020.row_sound (26 : Fin 128)) (range1387 z hz) (range2576 z hz)

theorem range2587 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2587 (u2587 z) :=
  Interval.mul (Block020.row_sound (27 : Fin 128)) (range2581 z hz) (range2575 z hz)

theorem range2588 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2588 (u2588 z) :=
  Interval.neg (Block020.row_sound (28 : Fin 128)) (range2587 z hz)

theorem range2589 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2589 (u2589 z) :=
  Interval.add (Block020.row_sound (29 : Fin 128)) (range2586 z hz) (range2588 z hz)

theorem range2590 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2590 (u2590 z) :=
  Interval.add (Block020.row_sound (30 : Fin 128)) (range132 z hz) (range1055 z hz)

theorem range2591 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2591 (u2591 z) :=
  Interval.add (Block020.row_sound (31 : Fin 128)) (range136 z hz) (range1057 z hz)

theorem range2592 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2592 (u2592 z) :=
  Interval.mul (Block020.row_sound (32 : Fin 128)) (range1288 z hz) (range2591 z hz)

theorem range2593 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2593 (u2593 z) :=
  Interval.mul (Block020.row_sound (33 : Fin 128)) (range1289 z hz) (range2590 z hz)

theorem range2594 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2594 (u2594 z) :=
  Interval.neg (Block020.row_sound (34 : Fin 128)) (range2593 z hz)

theorem range2595 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2595 (u2595 z) :=
  Interval.add (Block020.row_sound (35 : Fin 128)) (range2592 z hz) (range2594 z hz)

theorem range2596 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2596 (u2596 z) :=
  Interval.add (Block020.row_sound (36 : Fin 128)) (range189 z hz) (range500 z hz)

theorem range2597 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2597 (u2597 z) :=
  Interval.add (Block020.row_sound (37 : Fin 128)) (range193 z hz) (range502 z hz)

theorem range2598 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2598 (u2598 z) :=
  Interval.add (Block020.row_sound (38 : Fin 128)) (range273 z hz) (range500 z hz)

theorem range2599 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2599 (u2599 z) :=
  Interval.add (Block020.row_sound (39 : Fin 128)) (range276 z hz) (range502 z hz)

theorem range2600 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2600 (u2600 z) :=
  Interval.mul (Block020.row_sound (40 : Fin 128)) (range2596 z hz) (range2599 z hz)

theorem range2601 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2601 (u2601 z) :=
  Interval.mul (Block020.row_sound (41 : Fin 128)) (range2597 z hz) (range2598 z hz)

theorem range2602 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2602 (u2602 z) :=
  Interval.neg (Block020.row_sound (42 : Fin 128)) (range2601 z hz)

theorem range2603 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2603 (u2603 z) :=
  Interval.add (Block020.row_sound (43 : Fin 128)) (range2600 z hz) (range2602 z hz)

theorem range2604 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2604 (u2604 z) :=
  Interval.add (Block020.row_sound (44 : Fin 128)) (range113 z hz) (range500 z hz)

theorem range2605 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2605 (u2605 z) :=
  Interval.add (Block020.row_sound (45 : Fin 128)) (range119 z hz) (range502 z hz)

theorem range2606 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2606 (u2606 z) :=
  Interval.mul (Block020.row_sound (46 : Fin 128)) (range2596 z hz) (range2605 z hz)

theorem range2607 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2607 (u2607 z) :=
  Interval.mul (Block020.row_sound (47 : Fin 128)) (range2597 z hz) (range2604 z hz)

theorem range2608 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2608 (u2608 z) :=
  Interval.neg (Block020.row_sound (48 : Fin 128)) (range2607 z hz)

theorem range2609 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2609 (u2609 z) :=
  Interval.add (Block020.row_sound (49 : Fin 128)) (range2606 z hz) (range2608 z hz)

theorem range2610 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2610 (u2610 z) :=
  Interval.add (Block020.row_sound (50 : Fin 128)) (range113 z hz) (range1304 z hz)

theorem range2611 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2611 (u2611 z) :=
  Interval.add (Block020.row_sound (51 : Fin 128)) (range119 z hz) (range1782 z hz)

theorem range2612 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2612 (u2612 z) :=
  Interval.mul (Block020.row_sound (52 : Fin 128)) (range1387 z hz) (range2611 z hz)

theorem range2613 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2613 (u2613 z) :=
  Interval.mul (Block020.row_sound (53 : Fin 128)) (range2581 z hz) (range2610 z hz)

theorem range2614 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2614 (u2614 z) :=
  Interval.neg (Block020.row_sound (54 : Fin 128)) (range2613 z hz)

theorem range2615 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2615 (u2615 z) :=
  Interval.add (Block020.row_sound (55 : Fin 128)) (range2612 z hz) (range2614 z hz)

theorem range2616 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2616 (u2616 z) :=
  Interval.add (Block020.row_sound (56 : Fin 128)) (range113 z hz) (range1055 z hz)

theorem range2617 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2617 (u2617 z) :=
  Interval.add (Block020.row_sound (57 : Fin 128)) (range119 z hz) (range1057 z hz)

theorem range2618 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2618 (u2618 z) :=
  Interval.mul (Block020.row_sound (58 : Fin 128)) (range2590 z hz) (range2617 z hz)

theorem range2619 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2619 (u2619 z) :=
  Interval.mul (Block020.row_sound (59 : Fin 128)) (range2591 z hz) (range2616 z hz)

theorem range2620 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2620 (u2620 z) :=
  Interval.neg (Block020.row_sound (60 : Fin 128)) (range2619 z hz)

theorem range2621 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2621 (u2621 z) :=
  Interval.add (Block020.row_sound (61 : Fin 128)) (range2618 z hz) (range2620 z hz)

theorem range2622 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2622 (u2622 z) :=
  Interval.mul (Block020.row_sound (62 : Fin 128)) (range1288 z hz) (range2617 z hz)

theorem range2623 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2623 (u2623 z) :=
  Interval.mul (Block020.row_sound (63 : Fin 128)) (range1289 z hz) (range2616 z hz)

theorem range2624 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2624 (u2624 z) :=
  Interval.neg (Block020.row_sound (64 : Fin 128)) (range2623 z hz)

theorem range2625 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2625 (u2625 z) :=
  Interval.add (Block020.row_sound (65 : Fin 128)) (range2622 z hz) (range2624 z hz)

theorem range2626 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2626 (u2626 z) :=
  Interval.add (Block020.row_sound (66 : Fin 128)) (range119 z hz) (range1032 z hz)

theorem range2627 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2627 (u2627 z) :=
  Interval.mul (Block020.row_sound (67 : Fin 128)) (range2433 z hz) (range2626 z hz)

theorem range2628 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2628 (u2628 z) :=
  Interval.mul (Block020.row_sound (68 : Fin 128)) (range2533 z hz) (range2371 z hz)

theorem range2629 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2629 (u2629 z) :=
  Interval.neg (Block020.row_sound (69 : Fin 128)) (range2628 z hz)

theorem range2630 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2630 (u2630 z) :=
  Interval.add (Block020.row_sound (70 : Fin 128)) (range2627 z hz) (range2629 z hz)

theorem range2631 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2631 (u2631 z) :=
  Interval.add (Block020.row_sound (71 : Fin 128)) (range210 z hz) (range500 z hz)

theorem range2632 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2632 (u2632 z) :=
  Interval.add (Block020.row_sound (72 : Fin 128)) (range213 z hz) (range502 z hz)

theorem range2633 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2633 (u2633 z) :=
  Interval.mul (Block020.row_sound (73 : Fin 128)) (range2631 z hz) (range2597 z hz)

theorem range2634 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2634 (u2634 z) :=
  Interval.mul (Block020.row_sound (74 : Fin 128)) (range2632 z hz) (range2596 z hz)

theorem range2635 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2635 (u2635 z) :=
  Interval.neg (Block020.row_sound (75 : Fin 128)) (range2634 z hz)

theorem range2636 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2636 (u2636 z) :=
  Interval.add (Block020.row_sound (76 : Fin 128)) (range2633 z hz) (range2635 z hz)

theorem range2637 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2637 (u2637 z) :=
  Interval.mul (Block020.row_sound (77 : Fin 128)) (range2631 z hz) (range2605 z hz)

theorem range2638 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2638 (u2638 z) :=
  Interval.mul (Block020.row_sound (78 : Fin 128)) (range2632 z hz) (range2604 z hz)

theorem range2639 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2639 (u2639 z) :=
  Interval.neg (Block020.row_sound (79 : Fin 128)) (range2638 z hz)

theorem range2640 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2640 (u2640 z) :=
  Interval.add (Block020.row_sound (80 : Fin 128)) (range2637 z hz) (range2639 z hz)

theorem range2641 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2641 (u2641 z) :=
  Interval.add (Block020.row_sound (81 : Fin 128)) (range113 z hz) (range1684 z hz)

theorem range2642 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2642 (u2642 z) :=
  Interval.add (Block020.row_sound (82 : Fin 128)) (range119 z hz) (range1686 z hz)

theorem range2643 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2643 (u2643 z) :=
  Interval.mul (Block020.row_sound (83 : Fin 128)) (range1685 z hz) (range2642 z hz)

theorem range2644 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2644 (u2644 z) :=
  Interval.mul (Block020.row_sound (84 : Fin 128)) (range1688 z hz) (range2641 z hz)

theorem range2645 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2645 (u2645 z) :=
  Interval.neg (Block020.row_sound (85 : Fin 128)) (range2644 z hz)

theorem range2646 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2646 (u2646 z) :=
  Interval.add (Block020.row_sound (86 : Fin 128)) (range2643 z hz) (range2645 z hz)

theorem range2647 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2647 (u2647 z) :=
  Interval.mul (Block020.row_sound (87 : Fin 128)) (range504 z hz) (range2632 z hz)

theorem range2648 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2648 (u2648 z) :=
  Interval.mul (Block020.row_sound (88 : Fin 128)) (range505 z hz) (range2631 z hz)

theorem range2649 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2649 (u2649 z) :=
  Interval.neg (Block020.row_sound (89 : Fin 128)) (range2648 z hz)

theorem range2650 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2650 (u2650 z) :=
  Interval.add (Block020.row_sound (90 : Fin 128)) (range2647 z hz) (range2649 z hz)

theorem range2651 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2651 (u2651 z) :=
  Interval.mul (Block020.row_sound (91 : Fin 128)) (range504 z hz) (range2605 z hz)

theorem range2652 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2652 (u2652 z) :=
  Interval.mul (Block020.row_sound (92 : Fin 128)) (range505 z hz) (range2604 z hz)

theorem range2653 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2653 (u2653 z) :=
  Interval.neg (Block020.row_sound (93 : Fin 128)) (range2652 z hz)

theorem range2654 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2654 (u2654 z) :=
  Interval.add (Block020.row_sound (94 : Fin 128)) (range2651 z hz) (range2653 z hz)

theorem range2655 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2655 (u2655 z) :=
  Interval.add (Block020.row_sound (95 : Fin 128)) (range119 z hz) (range1573 z hz)

theorem range2656 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2656 (u2656 z) :=
  Interval.mul (Block020.row_sound (96 : Fin 128)) (range1581 z hz) (range2655 z hz)

theorem range2657 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2657 (u2657 z) :=
  Interval.mul (Block020.row_sound (97 : Fin 128)) (range1582 z hz) (range2365 z hz)

theorem range2658 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2658 (u2658 z) :=
  Interval.neg (Block020.row_sound (98 : Fin 128)) (range2657 z hz)

theorem range2659 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2659 (u2659 z) :=
  Interval.add (Block020.row_sound (99 : Fin 128)) (range2656 z hz) (range2658 z hz)

theorem range2660 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2660 (u2660 z) :=
  Interval.add (Block020.row_sound (100 : Fin 128)) (range270 z hz) (range1782 z hz)

theorem range2661 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2661 (u2661 z) :=
  Interval.mul (Block020.row_sound (101 : Fin 128)) (range1308 z hz) (range2581 z hz)

theorem range2662 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2662 (u2662 z) :=
  Interval.mul (Block020.row_sound (102 : Fin 128)) (range2660 z hz) (range1387 z hz)

theorem range2663 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2663 (u2663 z) :=
  Interval.neg (Block020.row_sound (103 : Fin 128)) (range2662 z hz)

theorem range2664 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2664 (u2664 z) :=
  Interval.add (Block020.row_sound (104 : Fin 128)) (range2661 z hz) (range2663 z hz)

theorem range2665 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2665 (u2665 z) :=
  Interval.add (Block020.row_sound (105 : Fin 128)) (range110 z hz) (range1782 z hz)

theorem range2666 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2666 (u2666 z) :=
  Interval.mul (Block020.row_sound (106 : Fin 128)) (range1308 z hz) (range2665 z hz)

theorem range2667 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2667 (u2667 z) :=
  Interval.mul (Block020.row_sound (107 : Fin 128)) (range2660 z hz) (range2353 z hz)

theorem range2668 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2668 (u2668 z) :=
  Interval.neg (Block020.row_sound (108 : Fin 128)) (range2667 z hz)

theorem range2669 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2669 (u2669 z) :=
  Interval.add (Block020.row_sound (109 : Fin 128)) (range2666 z hz) (range2668 z hz)

theorem range2670 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2670 (u2670 z) :=
  Interval.add (Block020.row_sound (110 : Fin 128)) (range110 z hz) (range1080 z hz)

theorem range2671 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2671 (u2671 z) :=
  Interval.mul (Block020.row_sound (111 : Fin 128)) (range1049 z hz) (range2670 z hz)

theorem range2672 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2672 (u2672 z) :=
  Interval.mul (Block020.row_sound (112 : Fin 128)) (range1273 z hz) (range2323 z hz)

theorem range2673 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2673 (u2673 z) :=
  Interval.neg (Block020.row_sound (113 : Fin 128)) (range2672 z hz)

theorem range2674 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2674 (u2674 z) :=
  Interval.add (Block020.row_sound (114 : Fin 128)) (range2671 z hz) (range2673 z hz)

theorem range2675 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2675 (u2675 z) :=
  Interval.add (Block020.row_sound (115 : Fin 128)) (range105 z hz) (range1055 z hz)

theorem range2676 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2676 (u2676 z) :=
  Interval.add (Block020.row_sound (116 : Fin 128)) (range110 z hz) (range1057 z hz)

theorem range2677 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2677 (u2677 z) :=
  Interval.mul (Block020.row_sound (117 : Fin 128)) (range1282 z hz) (range2676 z hz)

theorem range2678 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2678 (u2678 z) :=
  Interval.mul (Block020.row_sound (118 : Fin 128)) (range1695 z hz) (range2675 z hz)

theorem range2679 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2679 (u2679 z) :=
  Interval.neg (Block020.row_sound (119 : Fin 128)) (range2678 z hz)

theorem range2680 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2680 (u2680 z) :=
  Interval.add (Block020.row_sound (120 : Fin 128)) (range2677 z hz) (range2679 z hz)

theorem range2681 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2681 (u2681 z) :=
  Interval.mul (Block020.row_sound (121 : Fin 128)) (range2616 z hz) (range1695 z hz)

theorem range2682 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2682 (u2682 z) :=
  Interval.mul (Block020.row_sound (122 : Fin 128)) (range2617 z hz) (range1282 z hz)

theorem range2683 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2683 (u2683 z) :=
  Interval.neg (Block020.row_sound (123 : Fin 128)) (range2682 z hz)

theorem range2684 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2684 (u2684 z) :=
  Interval.add (Block020.row_sound (124 : Fin 128)) (range2681 z hz) (range2683 z hz)

theorem range2685 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2685 (u2685 z) :=
  Interval.mul (Block020.row_sound (125 : Fin 128)) (range2616 z hz) (range2676 z hz)

theorem range2686 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2686 (u2686 z) :=
  Interval.mul (Block020.row_sound (126 : Fin 128)) (range2617 z hz) (range2675 z hz)

theorem range2687 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2687 (u2687 z) :=
  Interval.neg (Block020.row_sound (127 : Fin 128)) (range2686 z hz)

end DiskCovering.N27.Upper.Circuit
