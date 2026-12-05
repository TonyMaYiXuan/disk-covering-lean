module

public import DiskCovering.N27.Upper.Ranges.Block006
meta import DiskCovering.N27.Upper.Ranges.Block006
public import DiskCovering.N27.Upper.RangeData.Block007
meta import DiskCovering.N27.Upper.RangeData.Block007

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block007

def rows : Array IntervalCheckRow.Row := #[
  .add b893 b895 b896,
  .mul b896 b881 b897,
  .neg b897 b898,
  .add b892 b898 b899,
  .mul b16 b887 b900,
  .inv b900 b901,
  .mul b899 b901 b902,
  .add b166 b902 b903,
  .mul b879 b896 b904,
  .mul b882 b891 b905,
  .neg b905 b906,
  .add b904 b906 b907,
  .mul b343 b887 b908,
  .inv b908 b909,
  .mul b907 b909 b910,
  .add b169 b910 b911,
  .mul b111 b312 b912,
  .add b839 b912 b913,
  .add b839 b844 b914,
  .add b196 b880 b915,
  .add b214 b878 b916,
  .add b215 b880 b917,
  .mul b882 b917 b918,
  .mul b915 b916 b919,
  .neg b919 b920,
  .add b918 b920 b921,
  .mul b12 b915 b922,
  .mul b922 b915 b923,
  .add b893 b923 b924,
  .mul b924 b917 b925,
  .mul b916 b916 b926,
  .mul b12 b917 b927,
  .mul b927 b917 b928,
  .add b926 b928 b929,
  .mul b929 b915 b930,
  .neg b930 b931,
  .add b925 b931 b932,
  .mul b16 b921 b933,
  .inv b933 b934,
  .mul b932 b934 b935,
  .add b166 b935 b936,
  .mul b882 b929 b937,
  .mul b916 b924 b938,
  .neg b938 b939,
  .add b937 b939 b940,
  .mul b343 b921 b941,
  .inv b941 b942,
  .mul b940 b942 b943,
  .add b169 b943 b944,
  .neg b282 b945,
  .add b282 b945 b946,
  .neg b284 b947,
  .add b285 b947 b948,
  .add b235 b945 b949,
  .add b238 b947 b950,
  .mul b946 b950 b951,
  .mul b948 b949 b952,
  .neg b952 b953,
  .add b951 b953 b954,
  .add b278 b945 b955,
  .add b280 b947 b956,
  .mul b949 b956 b957,
  .mul b950 b955 b958,
  .neg b958 b959,
  .add b957 b959 b960,
  .mul b946 b956 b961,
  .mul b948 b955 b962,
  .neg b962 b963,
  .add b961 b963 b964,
  .neg b285 b965,
  .add b238 b965 b966,
  .add b280 b965 b967,
  .mul b949 b967 b968,
  .mul b966 b955 b969,
  .neg b969 b970,
  .add b968 b970 b971,
  .add b286 b965 b972,
  .mul b955 b966 b973,
  .mul b972 b949 b974,
  .neg b974 b975,
  .add b973 b975 b976,
  .mul b955 b967 b977,
  .mul b972 b955 b978,
  .neg b978 b979,
  .add b977 b979 b980,
  .neg b278 b981,
  .add b235 b981 b982,
  .neg b286 b983,
  .add b238 b983 b984,
  .add b278 b981 b985,
  .add b280 b983 b986,
  .mul b982 b986 b987,
  .mul b984 b985 b988,
  .neg b988 b989,
  .add b987 b989 b990,
  .add b287 b981 b991,
  .add b288 b983 b992,
  .mul b991 b984 b993,
  .mul b992 b982 b994,
  .neg b994 b995,
  .add b993 b995 b996,
  .mul b991 b986 b997,
  .mul b992 b985 b998,
  .neg b998 b999,
  .add b997 b999 b1000,
  .neg b287 b1001,
  .add b235 b1001 b1002,
  .neg b288 b1003,
  .add b238 b1003 b1004,
  .add b278 b1001 b1005,
  .add b280 b1003 b1006,
  .mul b1002 b1006 b1007,
  .mul b1004 b1005 b1008,
  .neg b1008 b1009,
  .add b1007 b1009 b1010,
  .add b266 b1001 b1011,
  .add b289 b1003 b1012,
  .mul b1011 b1004 b1013,
  .mul b1012 b1002 b1014,
  .neg b1014 b1015,
  .add b1013 b1015 b1016,
  .mul b1011 b1006 b1017,
  .mul b1012 b1005 b1018,
  .neg b1018 b1019,
  .add b1017 b1019 b1020,
  .neg b266 b1021,
  .add b235 b1021 b1022,
  .neg b289 b1023]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block007

theorem range896 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b896 (u896 z) :=
  Interval.add (Block007.row_sound (0 : Fin 128)) (range893 z hz) (range895 z hz)

theorem range897 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b897 (u897 z) :=
  Interval.mul (Block007.row_sound (1 : Fin 128)) (range896 z hz) (range881 z hz)

theorem range898 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b898 (u898 z) :=
  Interval.neg (Block007.row_sound (2 : Fin 128)) (range897 z hz)

theorem range899 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b899 (u899 z) :=
  Interval.add (Block007.row_sound (3 : Fin 128)) (range892 z hz) (range898 z hz)

theorem range900 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b900 (u900 z) :=
  Interval.mul (Block007.row_sound (4 : Fin 128)) (range16 z hz) (range887 z hz)

theorem range901 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b901 (u901 z) :=
  Interval.inv (Block007.row_sound (5 : Fin 128)) (range900 z hz)

theorem range902 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b902 (u902 z) :=
  Interval.mul (Block007.row_sound (6 : Fin 128)) (range899 z hz) (range901 z hz)

theorem range903 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b903 (u903 z) :=
  Interval.add (Block007.row_sound (7 : Fin 128)) (range166 z hz) (range902 z hz)

theorem range904 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b904 (u904 z) :=
  Interval.mul (Block007.row_sound (8 : Fin 128)) (range879 z hz) (range896 z hz)

theorem range905 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b905 (u905 z) :=
  Interval.mul (Block007.row_sound (9 : Fin 128)) (range882 z hz) (range891 z hz)

theorem range906 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b906 (u906 z) :=
  Interval.neg (Block007.row_sound (10 : Fin 128)) (range905 z hz)

theorem range907 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b907 (u907 z) :=
  Interval.add (Block007.row_sound (11 : Fin 128)) (range904 z hz) (range906 z hz)

theorem range908 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b908 (u908 z) :=
  Interval.mul (Block007.row_sound (12 : Fin 128)) (range343 z hz) (range887 z hz)

theorem range909 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b909 (u909 z) :=
  Interval.inv (Block007.row_sound (13 : Fin 128)) (range908 z hz)

theorem range910 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b910 (u910 z) :=
  Interval.mul (Block007.row_sound (14 : Fin 128)) (range907 z hz) (range909 z hz)

theorem range911 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b911 (u911 z) :=
  Interval.add (Block007.row_sound (15 : Fin 128)) (range169 z hz) (range910 z hz)

theorem range912 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b912 (u912 z) :=
  Interval.mul (Block007.row_sound (16 : Fin 128)) (range111 z hz) (range312 z hz)

theorem range913 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b913 (u913 z) :=
  Interval.add (Block007.row_sound (17 : Fin 128)) (range839 z hz) (range912 z hz)

theorem range914 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b914 (u914 z) :=
  Interval.add (Block007.row_sound (18 : Fin 128)) (range839 z hz) (range844 z hz)

theorem range915 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b915 (u915 z) :=
  Interval.add (Block007.row_sound (19 : Fin 128)) (range196 z hz) (range880 z hz)

theorem range916 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b916 (u916 z) :=
  Interval.add (Block007.row_sound (20 : Fin 128)) (range214 z hz) (range878 z hz)

theorem range917 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b917 (u917 z) :=
  Interval.add (Block007.row_sound (21 : Fin 128)) (range215 z hz) (range880 z hz)

theorem range918 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b918 (u918 z) :=
  Interval.mul (Block007.row_sound (22 : Fin 128)) (range882 z hz) (range917 z hz)

theorem range919 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b919 (u919 z) :=
  Interval.mul (Block007.row_sound (23 : Fin 128)) (range915 z hz) (range916 z hz)

theorem range920 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b920 (u920 z) :=
  Interval.neg (Block007.row_sound (24 : Fin 128)) (range919 z hz)

theorem range921 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b921 (u921 z) :=
  Interval.add (Block007.row_sound (25 : Fin 128)) (range918 z hz) (range920 z hz)

theorem range922 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b922 (u922 z) :=
  Interval.mul (Block007.row_sound (26 : Fin 128)) (range12 z hz) (range915 z hz)

theorem range923 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b923 (u923 z) :=
  Interval.mul (Block007.row_sound (27 : Fin 128)) (range922 z hz) (range915 z hz)

theorem range924 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b924 (u924 z) :=
  Interval.add (Block007.row_sound (28 : Fin 128)) (range893 z hz) (range923 z hz)

theorem range925 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b925 (u925 z) :=
  Interval.mul (Block007.row_sound (29 : Fin 128)) (range924 z hz) (range917 z hz)

theorem range926 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b926 (u926 z) :=
  Interval.mul (Block007.row_sound (30 : Fin 128)) (range916 z hz) (range916 z hz)

theorem range927 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b927 (u927 z) :=
  Interval.mul (Block007.row_sound (31 : Fin 128)) (range12 z hz) (range917 z hz)

theorem range928 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b928 (u928 z) :=
  Interval.mul (Block007.row_sound (32 : Fin 128)) (range927 z hz) (range917 z hz)

theorem range929 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b929 (u929 z) :=
  Interval.add (Block007.row_sound (33 : Fin 128)) (range926 z hz) (range928 z hz)

theorem range930 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b930 (u930 z) :=
  Interval.mul (Block007.row_sound (34 : Fin 128)) (range929 z hz) (range915 z hz)

theorem range931 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b931 (u931 z) :=
  Interval.neg (Block007.row_sound (35 : Fin 128)) (range930 z hz)

theorem range932 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b932 (u932 z) :=
  Interval.add (Block007.row_sound (36 : Fin 128)) (range925 z hz) (range931 z hz)

theorem range933 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b933 (u933 z) :=
  Interval.mul (Block007.row_sound (37 : Fin 128)) (range16 z hz) (range921 z hz)

theorem range934 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b934 (u934 z) :=
  Interval.inv (Block007.row_sound (38 : Fin 128)) (range933 z hz)

theorem range935 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b935 (u935 z) :=
  Interval.mul (Block007.row_sound (39 : Fin 128)) (range932 z hz) (range934 z hz)

theorem range936 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b936 (u936 z) :=
  Interval.add (Block007.row_sound (40 : Fin 128)) (range166 z hz) (range935 z hz)

theorem range937 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b937 (u937 z) :=
  Interval.mul (Block007.row_sound (41 : Fin 128)) (range882 z hz) (range929 z hz)

theorem range938 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b938 (u938 z) :=
  Interval.mul (Block007.row_sound (42 : Fin 128)) (range916 z hz) (range924 z hz)

theorem range939 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b939 (u939 z) :=
  Interval.neg (Block007.row_sound (43 : Fin 128)) (range938 z hz)

theorem range940 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b940 (u940 z) :=
  Interval.add (Block007.row_sound (44 : Fin 128)) (range937 z hz) (range939 z hz)

theorem range941 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b941 (u941 z) :=
  Interval.mul (Block007.row_sound (45 : Fin 128)) (range343 z hz) (range921 z hz)

theorem range942 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b942 (u942 z) :=
  Interval.inv (Block007.row_sound (46 : Fin 128)) (range941 z hz)

theorem range943 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b943 (u943 z) :=
  Interval.mul (Block007.row_sound (47 : Fin 128)) (range940 z hz) (range942 z hz)

theorem range944 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b944 (u944 z) :=
  Interval.add (Block007.row_sound (48 : Fin 128)) (range169 z hz) (range943 z hz)

theorem range945 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b945 (u945 z) :=
  Interval.neg (Block007.row_sound (49 : Fin 128)) (range282 z hz)

theorem range946 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b946 (u946 z) :=
  Interval.add (Block007.row_sound (50 : Fin 128)) (range282 z hz) (range945 z hz)

theorem range947 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b947 (u947 z) :=
  Interval.neg (Block007.row_sound (51 : Fin 128)) (range284 z hz)

theorem range948 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b948 (u948 z) :=
  Interval.add (Block007.row_sound (52 : Fin 128)) (range285 z hz) (range947 z hz)

theorem range949 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b949 (u949 z) :=
  Interval.add (Block007.row_sound (53 : Fin 128)) (range235 z hz) (range945 z hz)

theorem range950 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b950 (u950 z) :=
  Interval.add (Block007.row_sound (54 : Fin 128)) (range238 z hz) (range947 z hz)

theorem range951 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b951 (u951 z) :=
  Interval.mul (Block007.row_sound (55 : Fin 128)) (range946 z hz) (range950 z hz)

theorem range952 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b952 (u952 z) :=
  Interval.mul (Block007.row_sound (56 : Fin 128)) (range948 z hz) (range949 z hz)

theorem range953 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b953 (u953 z) :=
  Interval.neg (Block007.row_sound (57 : Fin 128)) (range952 z hz)

theorem range954 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b954 (u954 z) :=
  Interval.add (Block007.row_sound (58 : Fin 128)) (range951 z hz) (range953 z hz)

theorem range955 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b955 (u955 z) :=
  Interval.add (Block007.row_sound (59 : Fin 128)) (range278 z hz) (range945 z hz)

theorem range956 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b956 (u956 z) :=
  Interval.add (Block007.row_sound (60 : Fin 128)) (range280 z hz) (range947 z hz)

theorem range957 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b957 (u957 z) :=
  Interval.mul (Block007.row_sound (61 : Fin 128)) (range949 z hz) (range956 z hz)

theorem range958 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b958 (u958 z) :=
  Interval.mul (Block007.row_sound (62 : Fin 128)) (range950 z hz) (range955 z hz)

theorem range959 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b959 (u959 z) :=
  Interval.neg (Block007.row_sound (63 : Fin 128)) (range958 z hz)

theorem range960 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b960 (u960 z) :=
  Interval.add (Block007.row_sound (64 : Fin 128)) (range957 z hz) (range959 z hz)

theorem range961 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b961 (u961 z) :=
  Interval.mul (Block007.row_sound (65 : Fin 128)) (range946 z hz) (range956 z hz)

theorem range962 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b962 (u962 z) :=
  Interval.mul (Block007.row_sound (66 : Fin 128)) (range948 z hz) (range955 z hz)

theorem range963 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b963 (u963 z) :=
  Interval.neg (Block007.row_sound (67 : Fin 128)) (range962 z hz)

theorem range964 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b964 (u964 z) :=
  Interval.add (Block007.row_sound (68 : Fin 128)) (range961 z hz) (range963 z hz)

theorem range965 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b965 (u965 z) :=
  Interval.neg (Block007.row_sound (69 : Fin 128)) (range285 z hz)

theorem range966 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b966 (u966 z) :=
  Interval.add (Block007.row_sound (70 : Fin 128)) (range238 z hz) (range965 z hz)

theorem range967 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b967 (u967 z) :=
  Interval.add (Block007.row_sound (71 : Fin 128)) (range280 z hz) (range965 z hz)

theorem range968 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b968 (u968 z) :=
  Interval.mul (Block007.row_sound (72 : Fin 128)) (range949 z hz) (range967 z hz)

theorem range969 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b969 (u969 z) :=
  Interval.mul (Block007.row_sound (73 : Fin 128)) (range966 z hz) (range955 z hz)

theorem range970 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b970 (u970 z) :=
  Interval.neg (Block007.row_sound (74 : Fin 128)) (range969 z hz)

theorem range971 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b971 (u971 z) :=
  Interval.add (Block007.row_sound (75 : Fin 128)) (range968 z hz) (range970 z hz)

theorem range972 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b972 (u972 z) :=
  Interval.add (Block007.row_sound (76 : Fin 128)) (range286 z hz) (range965 z hz)

theorem range973 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b973 (u973 z) :=
  Interval.mul (Block007.row_sound (77 : Fin 128)) (range955 z hz) (range966 z hz)

theorem range974 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b974 (u974 z) :=
  Interval.mul (Block007.row_sound (78 : Fin 128)) (range972 z hz) (range949 z hz)

theorem range975 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b975 (u975 z) :=
  Interval.neg (Block007.row_sound (79 : Fin 128)) (range974 z hz)

theorem range976 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b976 (u976 z) :=
  Interval.add (Block007.row_sound (80 : Fin 128)) (range973 z hz) (range975 z hz)

theorem range977 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b977 (u977 z) :=
  Interval.mul (Block007.row_sound (81 : Fin 128)) (range955 z hz) (range967 z hz)

theorem range978 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b978 (u978 z) :=
  Interval.mul (Block007.row_sound (82 : Fin 128)) (range972 z hz) (range955 z hz)

theorem range979 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b979 (u979 z) :=
  Interval.neg (Block007.row_sound (83 : Fin 128)) (range978 z hz)

theorem range980 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b980 (u980 z) :=
  Interval.add (Block007.row_sound (84 : Fin 128)) (range977 z hz) (range979 z hz)

theorem range981 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b981 (u981 z) :=
  Interval.neg (Block007.row_sound (85 : Fin 128)) (range278 z hz)

theorem range982 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b982 (u982 z) :=
  Interval.add (Block007.row_sound (86 : Fin 128)) (range235 z hz) (range981 z hz)

theorem range983 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b983 (u983 z) :=
  Interval.neg (Block007.row_sound (87 : Fin 128)) (range286 z hz)

theorem range984 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b984 (u984 z) :=
  Interval.add (Block007.row_sound (88 : Fin 128)) (range238 z hz) (range983 z hz)

theorem range985 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b985 (u985 z) :=
  Interval.add (Block007.row_sound (89 : Fin 128)) (range278 z hz) (range981 z hz)

theorem range986 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b986 (u986 z) :=
  Interval.add (Block007.row_sound (90 : Fin 128)) (range280 z hz) (range983 z hz)

theorem range987 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b987 (u987 z) :=
  Interval.mul (Block007.row_sound (91 : Fin 128)) (range982 z hz) (range986 z hz)

theorem range988 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b988 (u988 z) :=
  Interval.mul (Block007.row_sound (92 : Fin 128)) (range984 z hz) (range985 z hz)

theorem range989 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b989 (u989 z) :=
  Interval.neg (Block007.row_sound (93 : Fin 128)) (range988 z hz)

theorem range990 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b990 (u990 z) :=
  Interval.add (Block007.row_sound (94 : Fin 128)) (range987 z hz) (range989 z hz)

theorem range991 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b991 (u991 z) :=
  Interval.add (Block007.row_sound (95 : Fin 128)) (range287 z hz) (range981 z hz)

theorem range992 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b992 (u992 z) :=
  Interval.add (Block007.row_sound (96 : Fin 128)) (range288 z hz) (range983 z hz)

theorem range993 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b993 (u993 z) :=
  Interval.mul (Block007.row_sound (97 : Fin 128)) (range991 z hz) (range984 z hz)

theorem range994 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b994 (u994 z) :=
  Interval.mul (Block007.row_sound (98 : Fin 128)) (range992 z hz) (range982 z hz)

theorem range995 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b995 (u995 z) :=
  Interval.neg (Block007.row_sound (99 : Fin 128)) (range994 z hz)

theorem range996 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b996 (u996 z) :=
  Interval.add (Block007.row_sound (100 : Fin 128)) (range993 z hz) (range995 z hz)

theorem range997 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b997 (u997 z) :=
  Interval.mul (Block007.row_sound (101 : Fin 128)) (range991 z hz) (range986 z hz)

theorem range998 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b998 (u998 z) :=
  Interval.mul (Block007.row_sound (102 : Fin 128)) (range992 z hz) (range985 z hz)

theorem range999 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b999 (u999 z) :=
  Interval.neg (Block007.row_sound (103 : Fin 128)) (range998 z hz)

theorem range1000 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1000 (u1000 z) :=
  Interval.add (Block007.row_sound (104 : Fin 128)) (range997 z hz) (range999 z hz)

theorem range1001 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1001 (u1001 z) :=
  Interval.neg (Block007.row_sound (105 : Fin 128)) (range287 z hz)

theorem range1002 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1002 (u1002 z) :=
  Interval.add (Block007.row_sound (106 : Fin 128)) (range235 z hz) (range1001 z hz)

theorem range1003 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1003 (u1003 z) :=
  Interval.neg (Block007.row_sound (107 : Fin 128)) (range288 z hz)

theorem range1004 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1004 (u1004 z) :=
  Interval.add (Block007.row_sound (108 : Fin 128)) (range238 z hz) (range1003 z hz)

theorem range1005 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1005 (u1005 z) :=
  Interval.add (Block007.row_sound (109 : Fin 128)) (range278 z hz) (range1001 z hz)

theorem range1006 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1006 (u1006 z) :=
  Interval.add (Block007.row_sound (110 : Fin 128)) (range280 z hz) (range1003 z hz)

theorem range1007 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1007 (u1007 z) :=
  Interval.mul (Block007.row_sound (111 : Fin 128)) (range1002 z hz) (range1006 z hz)

theorem range1008 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1008 (u1008 z) :=
  Interval.mul (Block007.row_sound (112 : Fin 128)) (range1004 z hz) (range1005 z hz)

theorem range1009 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1009 (u1009 z) :=
  Interval.neg (Block007.row_sound (113 : Fin 128)) (range1008 z hz)

theorem range1010 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1010 (u1010 z) :=
  Interval.add (Block007.row_sound (114 : Fin 128)) (range1007 z hz) (range1009 z hz)

theorem range1011 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1011 (u1011 z) :=
  Interval.add (Block007.row_sound (115 : Fin 128)) (range266 z hz) (range1001 z hz)

theorem range1012 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1012 (u1012 z) :=
  Interval.add (Block007.row_sound (116 : Fin 128)) (range289 z hz) (range1003 z hz)

theorem range1013 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1013 (u1013 z) :=
  Interval.mul (Block007.row_sound (117 : Fin 128)) (range1011 z hz) (range1004 z hz)

theorem range1014 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1014 (u1014 z) :=
  Interval.mul (Block007.row_sound (118 : Fin 128)) (range1012 z hz) (range1002 z hz)

theorem range1015 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1015 (u1015 z) :=
  Interval.neg (Block007.row_sound (119 : Fin 128)) (range1014 z hz)

theorem range1016 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1016 (u1016 z) :=
  Interval.add (Block007.row_sound (120 : Fin 128)) (range1013 z hz) (range1015 z hz)

theorem range1017 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1017 (u1017 z) :=
  Interval.mul (Block007.row_sound (121 : Fin 128)) (range1011 z hz) (range1006 z hz)

theorem range1018 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1018 (u1018 z) :=
  Interval.mul (Block007.row_sound (122 : Fin 128)) (range1012 z hz) (range1005 z hz)

theorem range1019 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1019 (u1019 z) :=
  Interval.neg (Block007.row_sound (123 : Fin 128)) (range1018 z hz)

theorem range1020 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1020 (u1020 z) :=
  Interval.add (Block007.row_sound (124 : Fin 128)) (range1017 z hz) (range1019 z hz)

theorem range1021 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1021 (u1021 z) :=
  Interval.neg (Block007.row_sound (125 : Fin 128)) (range266 z hz)

theorem range1022 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1022 (u1022 z) :=
  Interval.add (Block007.row_sound (126 : Fin 128)) (range235 z hz) (range1021 z hz)

theorem range1023 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1023 (u1023 z) :=
  Interval.neg (Block007.row_sound (127 : Fin 128)) (range289 z hz)

end DiskCovering.N27.Upper.Circuit
