module

public import DiskCovering.N27.Upper.Ranges.Block005
meta import DiskCovering.N27.Upper.Ranges.Block005
public import DiskCovering.N27.Upper.RangeData.Block006
meta import DiskCovering.N27.Upper.RangeData.Block006

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block006

def rows : Array IntervalCheckRow.Row := #[
  .add b214 b684 b768,
  .add b215 b686 b769,
  .add b189 b684 b770,
  .add b201 b686 b771,
  .mul b768 b771 b772,
  .mul b769 b770 b773,
  .neg b773 b774,
  .add b772 b774 b775,
  .mul b768 b768 b776,
  .mul b12 b769 b777,
  .mul b777 b769 b778,
  .add b776 b778 b779,
  .mul b779 b771 b780,
  .mul b770 b770 b781,
  .mul b12 b771 b782,
  .mul b782 b771 b783,
  .add b781 b783 b784,
  .mul b784 b769 b785,
  .neg b785 b786,
  .add b780 b786 b787,
  .mul b16 b775 b788,
  .inv b788 b789,
  .mul b787 b789 b790,
  .add b172 b790 b791,
  .mul b768 b784 b792,
  .mul b770 b779 b793,
  .neg b793 b794,
  .add b792 b794 b795,
  .mul b343 b775 b796,
  .inv b796 b797,
  .mul b795 b797 b798,
  .add b175 b798 b799,
  .add b725 b155 b800,
  .mul b106 b307 b801,
  .add b91 b801 b802,
  .add b802 b159 b803,
  .neg b176 b804,
  .add b204 b804 b805,
  .neg b177 b806,
  .add b207 b806 b807,
  .add b181 b804 b808,
  .add b198 b806 b809,
  .mul b805 b809 b810,
  .mul b807 b808 b811,
  .neg b811 b812,
  .add b810 b812 b813,
  .mul b805 b805 b814,
  .mul b12 b807 b815,
  .mul b815 b807 b816,
  .add b814 b816 b817,
  .mul b817 b809 b818,
  .mul b808 b808 b819,
  .mul b12 b809 b820,
  .mul b820 b809 b821,
  .add b819 b821 b822,
  .mul b822 b807 b823,
  .neg b823 b824,
  .add b818 b824 b825,
  .mul b16 b813 b826,
  .inv b826 b827,
  .mul b825 b827 b828,
  .add b176 b828 b829,
  .mul b805 b822 b830,
  .mul b808 b817 b831,
  .neg b831 b832,
  .add b830 b832 b833,
  .mul b343 b813 b834,
  .inv b834 b835,
  .mul b833 b835 b836,
  .add b177 b836 b837,
  .mul b100 b310 b838,
  .add b91 b838 b839,
  .mul b103 b312 b840,
  .add b839 b840 b841,
  .mul b106 b310 b842,
  .add b91 b842 b843,
  .mul b100 b312 b844,
  .add b843 b844 b845,
  .add b189 b804 b846,
  .add b193 b806 b847,
  .add b210 b804 b848,
  .add b213 b806 b849,
  .mul b846 b849 b850,
  .mul b847 b848 b851,
  .neg b851 b852,
  .add b850 b852 b853,
  .mul b846 b846 b854,
  .mul b12 b847 b855,
  .mul b855 b847 b856,
  .add b854 b856 b857,
  .mul b857 b849 b858,
  .mul b848 b848 b859,
  .mul b12 b849 b860,
  .mul b860 b849 b861,
  .add b859 b861 b862,
  .mul b862 b847 b863,
  .neg b863 b864,
  .add b858 b864 b865,
  .mul b16 b853 b866,
  .inv b866 b867,
  .mul b865 b867 b868,
  .add b176 b868 b869,
  .mul b846 b862 b870,
  .mul b848 b857 b871,
  .neg b871 b872,
  .add b870 b872 b873,
  .mul b343 b853 b874,
  .inv b874 b875,
  .mul b873 b875 b876,
  .add b177 b876 b877,
  .neg b166 b878,
  .add b210 b878 b879,
  .neg b169 b880,
  .add b213 b880 b881,
  .add b195 b878 b882,
  .add b200 b880 b883,
  .mul b879 b883 b884,
  .mul b881 b882 b885,
  .neg b885 b886,
  .add b884 b886 b887,
  .mul b879 b879 b888,
  .mul b12 b881 b889,
  .mul b889 b881 b890,
  .add b888 b890 b891,
  .mul b891 b883 b892,
  .mul b882 b882 b893,
  .mul b12 b883 b894,
  .mul b894 b883 b895]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block006

theorem range768 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b768 (u768 z) :=
  Interval.add (Block006.row_sound (0 : Fin 128)) (range214 z hz) (range684 z hz)

theorem range769 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b769 (u769 z) :=
  Interval.add (Block006.row_sound (1 : Fin 128)) (range215 z hz) (range686 z hz)

theorem range770 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b770 (u770 z) :=
  Interval.add (Block006.row_sound (2 : Fin 128)) (range189 z hz) (range684 z hz)

theorem range771 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b771 (u771 z) :=
  Interval.add (Block006.row_sound (3 : Fin 128)) (range201 z hz) (range686 z hz)

theorem range772 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b772 (u772 z) :=
  Interval.mul (Block006.row_sound (4 : Fin 128)) (range768 z hz) (range771 z hz)

theorem range773 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b773 (u773 z) :=
  Interval.mul (Block006.row_sound (5 : Fin 128)) (range769 z hz) (range770 z hz)

theorem range774 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b774 (u774 z) :=
  Interval.neg (Block006.row_sound (6 : Fin 128)) (range773 z hz)

theorem range775 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b775 (u775 z) :=
  Interval.add (Block006.row_sound (7 : Fin 128)) (range772 z hz) (range774 z hz)

theorem range776 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b776 (u776 z) :=
  Interval.mul (Block006.row_sound (8 : Fin 128)) (range768 z hz) (range768 z hz)

theorem range777 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b777 (u777 z) :=
  Interval.mul (Block006.row_sound (9 : Fin 128)) (range12 z hz) (range769 z hz)

theorem range778 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b778 (u778 z) :=
  Interval.mul (Block006.row_sound (10 : Fin 128)) (range777 z hz) (range769 z hz)

theorem range779 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b779 (u779 z) :=
  Interval.add (Block006.row_sound (11 : Fin 128)) (range776 z hz) (range778 z hz)

theorem range780 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b780 (u780 z) :=
  Interval.mul (Block006.row_sound (12 : Fin 128)) (range779 z hz) (range771 z hz)

theorem range781 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b781 (u781 z) :=
  Interval.mul (Block006.row_sound (13 : Fin 128)) (range770 z hz) (range770 z hz)

theorem range782 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b782 (u782 z) :=
  Interval.mul (Block006.row_sound (14 : Fin 128)) (range12 z hz) (range771 z hz)

theorem range783 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b783 (u783 z) :=
  Interval.mul (Block006.row_sound (15 : Fin 128)) (range782 z hz) (range771 z hz)

theorem range784 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b784 (u784 z) :=
  Interval.add (Block006.row_sound (16 : Fin 128)) (range781 z hz) (range783 z hz)

theorem range785 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b785 (u785 z) :=
  Interval.mul (Block006.row_sound (17 : Fin 128)) (range784 z hz) (range769 z hz)

theorem range786 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b786 (u786 z) :=
  Interval.neg (Block006.row_sound (18 : Fin 128)) (range785 z hz)

theorem range787 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b787 (u787 z) :=
  Interval.add (Block006.row_sound (19 : Fin 128)) (range780 z hz) (range786 z hz)

theorem range788 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b788 (u788 z) :=
  Interval.mul (Block006.row_sound (20 : Fin 128)) (range16 z hz) (range775 z hz)

theorem range789 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b789 (u789 z) :=
  Interval.inv (Block006.row_sound (21 : Fin 128)) (range788 z hz)

theorem range790 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b790 (u790 z) :=
  Interval.mul (Block006.row_sound (22 : Fin 128)) (range787 z hz) (range789 z hz)

theorem range791 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b791 (u791 z) :=
  Interval.add (Block006.row_sound (23 : Fin 128)) (range172 z hz) (range790 z hz)

theorem range792 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b792 (u792 z) :=
  Interval.mul (Block006.row_sound (24 : Fin 128)) (range768 z hz) (range784 z hz)

theorem range793 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b793 (u793 z) :=
  Interval.mul (Block006.row_sound (25 : Fin 128)) (range770 z hz) (range779 z hz)

theorem range794 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b794 (u794 z) :=
  Interval.neg (Block006.row_sound (26 : Fin 128)) (range793 z hz)

theorem range795 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b795 (u795 z) :=
  Interval.add (Block006.row_sound (27 : Fin 128)) (range792 z hz) (range794 z hz)

theorem range796 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b796 (u796 z) :=
  Interval.mul (Block006.row_sound (28 : Fin 128)) (range343 z hz) (range775 z hz)

theorem range797 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b797 (u797 z) :=
  Interval.inv (Block006.row_sound (29 : Fin 128)) (range796 z hz)

theorem range798 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b798 (u798 z) :=
  Interval.mul (Block006.row_sound (30 : Fin 128)) (range795 z hz) (range797 z hz)

theorem range799 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b799 (u799 z) :=
  Interval.add (Block006.row_sound (31 : Fin 128)) (range175 z hz) (range798 z hz)

theorem range800 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b800 (u800 z) :=
  Interval.add (Block006.row_sound (32 : Fin 128)) (range725 z hz) (range155 z hz)

theorem range801 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b801 (u801 z) :=
  Interval.mul (Block006.row_sound (33 : Fin 128)) (range106 z hz) (range307 z hz)

theorem range802 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b802 (u802 z) :=
  Interval.add (Block006.row_sound (34 : Fin 128)) (range91 z hz) (range801 z hz)

theorem range803 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b803 (u803 z) :=
  Interval.add (Block006.row_sound (35 : Fin 128)) (range802 z hz) (range159 z hz)

theorem range804 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b804 (u804 z) :=
  Interval.neg (Block006.row_sound (36 : Fin 128)) (range176 z hz)

theorem range805 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b805 (u805 z) :=
  Interval.add (Block006.row_sound (37 : Fin 128)) (range204 z hz) (range804 z hz)

theorem range806 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b806 (u806 z) :=
  Interval.neg (Block006.row_sound (38 : Fin 128)) (range177 z hz)

theorem range807 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b807 (u807 z) :=
  Interval.add (Block006.row_sound (39 : Fin 128)) (range207 z hz) (range806 z hz)

theorem range808 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b808 (u808 z) :=
  Interval.add (Block006.row_sound (40 : Fin 128)) (range181 z hz) (range804 z hz)

theorem range809 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b809 (u809 z) :=
  Interval.add (Block006.row_sound (41 : Fin 128)) (range198 z hz) (range806 z hz)

theorem range810 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b810 (u810 z) :=
  Interval.mul (Block006.row_sound (42 : Fin 128)) (range805 z hz) (range809 z hz)

theorem range811 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b811 (u811 z) :=
  Interval.mul (Block006.row_sound (43 : Fin 128)) (range807 z hz) (range808 z hz)

theorem range812 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b812 (u812 z) :=
  Interval.neg (Block006.row_sound (44 : Fin 128)) (range811 z hz)

theorem range813 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b813 (u813 z) :=
  Interval.add (Block006.row_sound (45 : Fin 128)) (range810 z hz) (range812 z hz)

theorem range814 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b814 (u814 z) :=
  Interval.mul (Block006.row_sound (46 : Fin 128)) (range805 z hz) (range805 z hz)

theorem range815 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b815 (u815 z) :=
  Interval.mul (Block006.row_sound (47 : Fin 128)) (range12 z hz) (range807 z hz)

theorem range816 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b816 (u816 z) :=
  Interval.mul (Block006.row_sound (48 : Fin 128)) (range815 z hz) (range807 z hz)

theorem range817 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b817 (u817 z) :=
  Interval.add (Block006.row_sound (49 : Fin 128)) (range814 z hz) (range816 z hz)

theorem range818 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b818 (u818 z) :=
  Interval.mul (Block006.row_sound (50 : Fin 128)) (range817 z hz) (range809 z hz)

theorem range819 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b819 (u819 z) :=
  Interval.mul (Block006.row_sound (51 : Fin 128)) (range808 z hz) (range808 z hz)

theorem range820 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b820 (u820 z) :=
  Interval.mul (Block006.row_sound (52 : Fin 128)) (range12 z hz) (range809 z hz)

theorem range821 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b821 (u821 z) :=
  Interval.mul (Block006.row_sound (53 : Fin 128)) (range820 z hz) (range809 z hz)

theorem range822 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b822 (u822 z) :=
  Interval.add (Block006.row_sound (54 : Fin 128)) (range819 z hz) (range821 z hz)

theorem range823 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b823 (u823 z) :=
  Interval.mul (Block006.row_sound (55 : Fin 128)) (range822 z hz) (range807 z hz)

theorem range824 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b824 (u824 z) :=
  Interval.neg (Block006.row_sound (56 : Fin 128)) (range823 z hz)

theorem range825 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b825 (u825 z) :=
  Interval.add (Block006.row_sound (57 : Fin 128)) (range818 z hz) (range824 z hz)

theorem range826 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b826 (u826 z) :=
  Interval.mul (Block006.row_sound (58 : Fin 128)) (range16 z hz) (range813 z hz)

theorem range827 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b827 (u827 z) :=
  Interval.inv (Block006.row_sound (59 : Fin 128)) (range826 z hz)

theorem range828 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b828 (u828 z) :=
  Interval.mul (Block006.row_sound (60 : Fin 128)) (range825 z hz) (range827 z hz)

theorem range829 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b829 (u829 z) :=
  Interval.add (Block006.row_sound (61 : Fin 128)) (range176 z hz) (range828 z hz)

theorem range830 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b830 (u830 z) :=
  Interval.mul (Block006.row_sound (62 : Fin 128)) (range805 z hz) (range822 z hz)

theorem range831 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b831 (u831 z) :=
  Interval.mul (Block006.row_sound (63 : Fin 128)) (range808 z hz) (range817 z hz)

theorem range832 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b832 (u832 z) :=
  Interval.neg (Block006.row_sound (64 : Fin 128)) (range831 z hz)

theorem range833 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b833 (u833 z) :=
  Interval.add (Block006.row_sound (65 : Fin 128)) (range830 z hz) (range832 z hz)

theorem range834 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b834 (u834 z) :=
  Interval.mul (Block006.row_sound (66 : Fin 128)) (range343 z hz) (range813 z hz)

theorem range835 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b835 (u835 z) :=
  Interval.inv (Block006.row_sound (67 : Fin 128)) (range834 z hz)

theorem range836 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b836 (u836 z) :=
  Interval.mul (Block006.row_sound (68 : Fin 128)) (range833 z hz) (range835 z hz)

theorem range837 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b837 (u837 z) :=
  Interval.add (Block006.row_sound (69 : Fin 128)) (range177 z hz) (range836 z hz)

theorem range838 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b838 (u838 z) :=
  Interval.mul (Block006.row_sound (70 : Fin 128)) (range100 z hz) (range310 z hz)

theorem range839 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b839 (u839 z) :=
  Interval.add (Block006.row_sound (71 : Fin 128)) (range91 z hz) (range838 z hz)

theorem range840 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b840 (u840 z) :=
  Interval.mul (Block006.row_sound (72 : Fin 128)) (range103 z hz) (range312 z hz)

theorem range841 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b841 (u841 z) :=
  Interval.add (Block006.row_sound (73 : Fin 128)) (range839 z hz) (range840 z hz)

theorem range842 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b842 (u842 z) :=
  Interval.mul (Block006.row_sound (74 : Fin 128)) (range106 z hz) (range310 z hz)

theorem range843 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b843 (u843 z) :=
  Interval.add (Block006.row_sound (75 : Fin 128)) (range91 z hz) (range842 z hz)

theorem range844 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b844 (u844 z) :=
  Interval.mul (Block006.row_sound (76 : Fin 128)) (range100 z hz) (range312 z hz)

theorem range845 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b845 (u845 z) :=
  Interval.add (Block006.row_sound (77 : Fin 128)) (range843 z hz) (range844 z hz)

theorem range846 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b846 (u846 z) :=
  Interval.add (Block006.row_sound (78 : Fin 128)) (range189 z hz) (range804 z hz)

theorem range847 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b847 (u847 z) :=
  Interval.add (Block006.row_sound (79 : Fin 128)) (range193 z hz) (range806 z hz)

theorem range848 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b848 (u848 z) :=
  Interval.add (Block006.row_sound (80 : Fin 128)) (range210 z hz) (range804 z hz)

theorem range849 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b849 (u849 z) :=
  Interval.add (Block006.row_sound (81 : Fin 128)) (range213 z hz) (range806 z hz)

theorem range850 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b850 (u850 z) :=
  Interval.mul (Block006.row_sound (82 : Fin 128)) (range846 z hz) (range849 z hz)

theorem range851 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b851 (u851 z) :=
  Interval.mul (Block006.row_sound (83 : Fin 128)) (range847 z hz) (range848 z hz)

theorem range852 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b852 (u852 z) :=
  Interval.neg (Block006.row_sound (84 : Fin 128)) (range851 z hz)

theorem range853 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b853 (u853 z) :=
  Interval.add (Block006.row_sound (85 : Fin 128)) (range850 z hz) (range852 z hz)

theorem range854 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b854 (u854 z) :=
  Interval.mul (Block006.row_sound (86 : Fin 128)) (range846 z hz) (range846 z hz)

theorem range855 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b855 (u855 z) :=
  Interval.mul (Block006.row_sound (87 : Fin 128)) (range12 z hz) (range847 z hz)

theorem range856 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b856 (u856 z) :=
  Interval.mul (Block006.row_sound (88 : Fin 128)) (range855 z hz) (range847 z hz)

theorem range857 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b857 (u857 z) :=
  Interval.add (Block006.row_sound (89 : Fin 128)) (range854 z hz) (range856 z hz)

theorem range858 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b858 (u858 z) :=
  Interval.mul (Block006.row_sound (90 : Fin 128)) (range857 z hz) (range849 z hz)

theorem range859 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b859 (u859 z) :=
  Interval.mul (Block006.row_sound (91 : Fin 128)) (range848 z hz) (range848 z hz)

theorem range860 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b860 (u860 z) :=
  Interval.mul (Block006.row_sound (92 : Fin 128)) (range12 z hz) (range849 z hz)

theorem range861 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b861 (u861 z) :=
  Interval.mul (Block006.row_sound (93 : Fin 128)) (range860 z hz) (range849 z hz)

theorem range862 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b862 (u862 z) :=
  Interval.add (Block006.row_sound (94 : Fin 128)) (range859 z hz) (range861 z hz)

theorem range863 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b863 (u863 z) :=
  Interval.mul (Block006.row_sound (95 : Fin 128)) (range862 z hz) (range847 z hz)

theorem range864 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b864 (u864 z) :=
  Interval.neg (Block006.row_sound (96 : Fin 128)) (range863 z hz)

theorem range865 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b865 (u865 z) :=
  Interval.add (Block006.row_sound (97 : Fin 128)) (range858 z hz) (range864 z hz)

theorem range866 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b866 (u866 z) :=
  Interval.mul (Block006.row_sound (98 : Fin 128)) (range16 z hz) (range853 z hz)

theorem range867 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b867 (u867 z) :=
  Interval.inv (Block006.row_sound (99 : Fin 128)) (range866 z hz)

theorem range868 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b868 (u868 z) :=
  Interval.mul (Block006.row_sound (100 : Fin 128)) (range865 z hz) (range867 z hz)

theorem range869 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b869 (u869 z) :=
  Interval.add (Block006.row_sound (101 : Fin 128)) (range176 z hz) (range868 z hz)

theorem range870 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b870 (u870 z) :=
  Interval.mul (Block006.row_sound (102 : Fin 128)) (range846 z hz) (range862 z hz)

theorem range871 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b871 (u871 z) :=
  Interval.mul (Block006.row_sound (103 : Fin 128)) (range848 z hz) (range857 z hz)

theorem range872 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b872 (u872 z) :=
  Interval.neg (Block006.row_sound (104 : Fin 128)) (range871 z hz)

theorem range873 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b873 (u873 z) :=
  Interval.add (Block006.row_sound (105 : Fin 128)) (range870 z hz) (range872 z hz)

theorem range874 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b874 (u874 z) :=
  Interval.mul (Block006.row_sound (106 : Fin 128)) (range343 z hz) (range853 z hz)

theorem range875 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b875 (u875 z) :=
  Interval.inv (Block006.row_sound (107 : Fin 128)) (range874 z hz)

theorem range876 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b876 (u876 z) :=
  Interval.mul (Block006.row_sound (108 : Fin 128)) (range873 z hz) (range875 z hz)

theorem range877 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b877 (u877 z) :=
  Interval.add (Block006.row_sound (109 : Fin 128)) (range177 z hz) (range876 z hz)

theorem range878 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b878 (u878 z) :=
  Interval.neg (Block006.row_sound (110 : Fin 128)) (range166 z hz)

theorem range879 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b879 (u879 z) :=
  Interval.add (Block006.row_sound (111 : Fin 128)) (range210 z hz) (range878 z hz)

theorem range880 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b880 (u880 z) :=
  Interval.neg (Block006.row_sound (112 : Fin 128)) (range169 z hz)

theorem range881 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b881 (u881 z) :=
  Interval.add (Block006.row_sound (113 : Fin 128)) (range213 z hz) (range880 z hz)

theorem range882 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b882 (u882 z) :=
  Interval.add (Block006.row_sound (114 : Fin 128)) (range195 z hz) (range878 z hz)

theorem range883 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b883 (u883 z) :=
  Interval.add (Block006.row_sound (115 : Fin 128)) (range200 z hz) (range880 z hz)

theorem range884 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b884 (u884 z) :=
  Interval.mul (Block006.row_sound (116 : Fin 128)) (range879 z hz) (range883 z hz)

theorem range885 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b885 (u885 z) :=
  Interval.mul (Block006.row_sound (117 : Fin 128)) (range881 z hz) (range882 z hz)

theorem range886 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b886 (u886 z) :=
  Interval.neg (Block006.row_sound (118 : Fin 128)) (range885 z hz)

theorem range887 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b887 (u887 z) :=
  Interval.add (Block006.row_sound (119 : Fin 128)) (range884 z hz) (range886 z hz)

theorem range888 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b888 (u888 z) :=
  Interval.mul (Block006.row_sound (120 : Fin 128)) (range879 z hz) (range879 z hz)

theorem range889 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b889 (u889 z) :=
  Interval.mul (Block006.row_sound (121 : Fin 128)) (range12 z hz) (range881 z hz)

theorem range890 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b890 (u890 z) :=
  Interval.mul (Block006.row_sound (122 : Fin 128)) (range889 z hz) (range881 z hz)

theorem range891 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b891 (u891 z) :=
  Interval.add (Block006.row_sound (123 : Fin 128)) (range888 z hz) (range890 z hz)

theorem range892 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b892 (u892 z) :=
  Interval.mul (Block006.row_sound (124 : Fin 128)) (range891 z hz) (range883 z hz)

theorem range893 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b893 (u893 z) :=
  Interval.mul (Block006.row_sound (125 : Fin 128)) (range882 z hz) (range882 z hz)

theorem range894 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b894 (u894 z) :=
  Interval.mul (Block006.row_sound (126 : Fin 128)) (range12 z hz) (range883 z hz)

theorem range895 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b895 (u895 z) :=
  Interval.mul (Block006.row_sound (127 : Fin 128)) (range894 z hz) (range883 z hz)

end DiskCovering.N27.Upper.Circuit
