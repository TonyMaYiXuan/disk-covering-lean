module

public import DiskCovering.N27.Upper.Ranges.Block022
meta import DiskCovering.N27.Upper.Ranges.Block022
public import DiskCovering.N27.Upper.RangeData.Block023
meta import DiskCovering.N27.Upper.RangeData.Block023

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block023

def rows : Array IntervalCheckRow.Row := #[
  .add b95 b1880 b2944,
  .add b117 b1882 b2945,
  .mul b1890 b2945 b2946,
  .mul b1891 b2944 b2947,
  .neg b2947 b2948,
  .add b2946 b2948 b2949,
  .mul b372 b2935 b2950,
  .mul b373 b2934 b2951,
  .neg b2951 b2952,
  .add b2950 b2952 b2953,
  .mul b373 b2906 b2954,
  .neg b2954 b2955,
  .add b2908 b2955 b2956,
  .add b117 b1807 b2957,
  .mul b1815 b2957 b2958,
  .mul b1816 b2912 b2959,
  .neg b2959 b2960,
  .add b2958 b2960 b2961,
  .add b294 b2109 b2962,
  .mul b2877 b2884 b2963,
  .mul b2962 b1809 b2964,
  .neg b2964 b2965,
  .add b2963 b2965 b2966,
  .add b99 b2109 b2967,
  .mul b2877 b2967 b2968,
  .mul b2962 b2912 b2969,
  .neg b2969 b2970,
  .add b2968 b2970 b2971,
  .add b99 b1153 b2972,
  .mul b1152 b2972 b2973,
  .mul b1154 b2928 b2974,
  .neg b2974 b2975,
  .add b2973 b2975 b2976,
  .add b99 b1235 b2977,
  .mul b1799 b2977 b2978,
  .mul b1910 b2918 b2979,
  .neg b2979 b2980,
  .add b2978 b2980 b2981,
  .mul b2918 b1910 b2982,
  .mul b2919 b1799 b2983,
  .neg b2983 b2984,
  .add b2982 b2984 b2985,
  .mul b2918 b2977 b2986,
  .mul b2919 b2918 b2987,
  .neg b2987 b2988,
  .add b2986 b2988 b2989,
  .add b181 b313 b2990,
  .neg b117 b2991,
  .add b185 b2991 b2992,
  .add b99 b2991 b2993,
  .mul b2990 b2993 b2994,
  .mul b2992 b314 b2995,
  .neg b2995 b2996,
  .add b2994 b2996 b2997,
  .mul b2150 b2962 b2998,
  .mul b2151 b2877 b2999,
  .neg b2999 b3000,
  .add b2998 b3000 b3001,
  .mul b2150 b2967 b3002,
  .mul b2151 b2912 b3003,
  .neg b3003 b3004,
  .add b3002 b3004 b3005,
  .add b242 b368 b3006,
  .add b294 b2188 b3007,
  .add b99 b2188 b3008,
  .mul b3006 b3008 b3009,
  .mul b3007 b2906 b3010,
  .neg b3010 b3011,
  .add b3009 b3011 b3012,
  .add b207 b2991 b3013,
  .mul b317 b2992 b3014,
  .mul b3013 b2990 b3015,
  .neg b3015 b3016,
  .add b3014 b3016 b3017,
  .mul b317 b2993 b3018,
  .mul b3013 b314 b3019,
  .neg b3019 b3020,
  .add b3018 b3020 b3021,
  .add b99 b1882 b3022,
  .mul b1890 b3022 b3023,
  .add b3023 b2948 b3024,
  .add b250 b1233 b3025,
  .add b254 b1235 b3026,
  .mul b1243 b3026 b3027,
  .mul b1244 b3025 b3028,
  .neg b3028 b3029,
  .add b3027 b3029 b3030,
  .mul b3025 b1236 b3031,
  .mul b3026 b1234 b3032,
  .neg b3032 b3033,
  .add b3031 b3033 b3034,
  .add b266 b1233 b3035,
  .add b270 b1235 b3036,
  .mul b1234 b3036 b3037,
  .mul b1236 b3035 b3038,
  .neg b3038 b3039,
  .add b3037 b3039 b3040,
  .add b273 b1233 b3041,
  .add b276 b1235 b3042,
  .mul b3035 b3042 b3043,
  .mul b3036 b3041 b3044,
  .neg b3044 b3045,
  .add b3043 b3045 b3046,
  .add b278 b1233 b3047,
  .add b280 b1235 b3048,
  .mul b3041 b3048 b3049,
  .mul b3042 b3047 b3050,
  .neg b3050 b3051,
  .add b3049 b3051 b3052,
  .add b282 b1233 b3053,
  .add b284 b1235 b3054,
  .mul b3047 b3054 b3055,
  .mul b3048 b3053 b3056,
  .neg b3056 b3057,
  .add b3055 b3057 b3058,
  .add b285 b1235 b3059,
  .mul b3053 b3059 b3060,
  .mul b3054 b3053 b3061,
  .neg b3061 b3062,
  .add b3060 b3062 b3063,
  .add b286 b1235 b3064,
  .mul b3053 b3064 b3065,
  .mul b3059 b3047 b3066,
  .neg b3066 b3067,
  .add b3065 b3067 b3068,
  .add b287 b1233 b3069,
  .add b288 b1235 b3070,
  .mul b3047 b3070 b3071]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block023

theorem range2944 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2944 (u2944 z) :=
  Interval.add (Block023.row_sound (0 : Fin 128)) (range95 z hz) (range1880 z hz)

theorem range2945 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2945 (u2945 z) :=
  Interval.add (Block023.row_sound (1 : Fin 128)) (range117 z hz) (range1882 z hz)

theorem range2946 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2946 (u2946 z) :=
  Interval.mul (Block023.row_sound (2 : Fin 128)) (range1890 z hz) (range2945 z hz)

theorem range2947 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2947 (u2947 z) :=
  Interval.mul (Block023.row_sound (3 : Fin 128)) (range1891 z hz) (range2944 z hz)

theorem range2948 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2948 (u2948 z) :=
  Interval.neg (Block023.row_sound (4 : Fin 128)) (range2947 z hz)

theorem range2949 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2949 (u2949 z) :=
  Interval.add (Block023.row_sound (5 : Fin 128)) (range2946 z hz) (range2948 z hz)

theorem range2950 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2950 (u2950 z) :=
  Interval.mul (Block023.row_sound (6 : Fin 128)) (range372 z hz) (range2935 z hz)

theorem range2951 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2951 (u2951 z) :=
  Interval.mul (Block023.row_sound (7 : Fin 128)) (range373 z hz) (range2934 z hz)

theorem range2952 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2952 (u2952 z) :=
  Interval.neg (Block023.row_sound (8 : Fin 128)) (range2951 z hz)

theorem range2953 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2953 (u2953 z) :=
  Interval.add (Block023.row_sound (9 : Fin 128)) (range2950 z hz) (range2952 z hz)

theorem range2954 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2954 (u2954 z) :=
  Interval.mul (Block023.row_sound (10 : Fin 128)) (range373 z hz) (range2906 z hz)

theorem range2955 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2955 (u2955 z) :=
  Interval.neg (Block023.row_sound (11 : Fin 128)) (range2954 z hz)

theorem range2956 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2956 (u2956 z) :=
  Interval.add (Block023.row_sound (12 : Fin 128)) (range2908 z hz) (range2955 z hz)

theorem range2957 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2957 (u2957 z) :=
  Interval.add (Block023.row_sound (13 : Fin 128)) (range117 z hz) (range1807 z hz)

theorem range2958 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2958 (u2958 z) :=
  Interval.mul (Block023.row_sound (14 : Fin 128)) (range1815 z hz) (range2957 z hz)

theorem range2959 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2959 (u2959 z) :=
  Interval.mul (Block023.row_sound (15 : Fin 128)) (range1816 z hz) (range2912 z hz)

theorem range2960 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2960 (u2960 z) :=
  Interval.neg (Block023.row_sound (16 : Fin 128)) (range2959 z hz)

theorem range2961 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2961 (u2961 z) :=
  Interval.add (Block023.row_sound (17 : Fin 128)) (range2958 z hz) (range2960 z hz)

theorem range2962 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2962 (u2962 z) :=
  Interval.add (Block023.row_sound (18 : Fin 128)) (range294 z hz) (range2109 z hz)

theorem range2963 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2963 (u2963 z) :=
  Interval.mul (Block023.row_sound (19 : Fin 128)) (range2877 z hz) (range2884 z hz)

theorem range2964 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2964 (u2964 z) :=
  Interval.mul (Block023.row_sound (20 : Fin 128)) (range2962 z hz) (range1809 z hz)

theorem range2965 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2965 (u2965 z) :=
  Interval.neg (Block023.row_sound (21 : Fin 128)) (range2964 z hz)

theorem range2966 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2966 (u2966 z) :=
  Interval.add (Block023.row_sound (22 : Fin 128)) (range2963 z hz) (range2965 z hz)

theorem range2967 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2967 (u2967 z) :=
  Interval.add (Block023.row_sound (23 : Fin 128)) (range99 z hz) (range2109 z hz)

theorem range2968 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2968 (u2968 z) :=
  Interval.mul (Block023.row_sound (24 : Fin 128)) (range2877 z hz) (range2967 z hz)

theorem range2969 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2969 (u2969 z) :=
  Interval.mul (Block023.row_sound (25 : Fin 128)) (range2962 z hz) (range2912 z hz)

theorem range2970 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2970 (u2970 z) :=
  Interval.neg (Block023.row_sound (26 : Fin 128)) (range2969 z hz)

theorem range2971 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2971 (u2971 z) :=
  Interval.add (Block023.row_sound (27 : Fin 128)) (range2968 z hz) (range2970 z hz)

theorem range2972 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2972 (u2972 z) :=
  Interval.add (Block023.row_sound (28 : Fin 128)) (range99 z hz) (range1153 z hz)

theorem range2973 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2973 (u2973 z) :=
  Interval.mul (Block023.row_sound (29 : Fin 128)) (range1152 z hz) (range2972 z hz)

theorem range2974 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2974 (u2974 z) :=
  Interval.mul (Block023.row_sound (30 : Fin 128)) (range1154 z hz) (range2928 z hz)

theorem range2975 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2975 (u2975 z) :=
  Interval.neg (Block023.row_sound (31 : Fin 128)) (range2974 z hz)

theorem range2976 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2976 (u2976 z) :=
  Interval.add (Block023.row_sound (32 : Fin 128)) (range2973 z hz) (range2975 z hz)

theorem range2977 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2977 (u2977 z) :=
  Interval.add (Block023.row_sound (33 : Fin 128)) (range99 z hz) (range1235 z hz)

theorem range2978 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2978 (u2978 z) :=
  Interval.mul (Block023.row_sound (34 : Fin 128)) (range1799 z hz) (range2977 z hz)

theorem range2979 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2979 (u2979 z) :=
  Interval.mul (Block023.row_sound (35 : Fin 128)) (range1910 z hz) (range2918 z hz)

theorem range2980 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2980 (u2980 z) :=
  Interval.neg (Block023.row_sound (36 : Fin 128)) (range2979 z hz)

theorem range2981 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2981 (u2981 z) :=
  Interval.add (Block023.row_sound (37 : Fin 128)) (range2978 z hz) (range2980 z hz)

theorem range2982 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2982 (u2982 z) :=
  Interval.mul (Block023.row_sound (38 : Fin 128)) (range2918 z hz) (range1910 z hz)

theorem range2983 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2983 (u2983 z) :=
  Interval.mul (Block023.row_sound (39 : Fin 128)) (range2919 z hz) (range1799 z hz)

theorem range2984 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2984 (u2984 z) :=
  Interval.neg (Block023.row_sound (40 : Fin 128)) (range2983 z hz)

theorem range2985 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2985 (u2985 z) :=
  Interval.add (Block023.row_sound (41 : Fin 128)) (range2982 z hz) (range2984 z hz)

theorem range2986 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2986 (u2986 z) :=
  Interval.mul (Block023.row_sound (42 : Fin 128)) (range2918 z hz) (range2977 z hz)

theorem range2987 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2987 (u2987 z) :=
  Interval.mul (Block023.row_sound (43 : Fin 128)) (range2919 z hz) (range2918 z hz)

theorem range2988 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2988 (u2988 z) :=
  Interval.neg (Block023.row_sound (44 : Fin 128)) (range2987 z hz)

theorem range2989 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2989 (u2989 z) :=
  Interval.add (Block023.row_sound (45 : Fin 128)) (range2986 z hz) (range2988 z hz)

theorem range2990 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2990 (u2990 z) :=
  Interval.add (Block023.row_sound (46 : Fin 128)) (range181 z hz) (range313 z hz)

theorem range2991 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2991 (u2991 z) :=
  Interval.neg (Block023.row_sound (47 : Fin 128)) (range117 z hz)

theorem range2992 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2992 (u2992 z) :=
  Interval.add (Block023.row_sound (48 : Fin 128)) (range185 z hz) (range2991 z hz)

theorem range2993 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2993 (u2993 z) :=
  Interval.add (Block023.row_sound (49 : Fin 128)) (range99 z hz) (range2991 z hz)

theorem range2994 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2994 (u2994 z) :=
  Interval.mul (Block023.row_sound (50 : Fin 128)) (range2990 z hz) (range2993 z hz)

theorem range2995 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2995 (u2995 z) :=
  Interval.mul (Block023.row_sound (51 : Fin 128)) (range2992 z hz) (range314 z hz)

theorem range2996 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2996 (u2996 z) :=
  Interval.neg (Block023.row_sound (52 : Fin 128)) (range2995 z hz)

theorem range2997 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2997 (u2997 z) :=
  Interval.add (Block023.row_sound (53 : Fin 128)) (range2994 z hz) (range2996 z hz)

theorem range2998 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2998 (u2998 z) :=
  Interval.mul (Block023.row_sound (54 : Fin 128)) (range2150 z hz) (range2962 z hz)

theorem range2999 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2999 (u2999 z) :=
  Interval.mul (Block023.row_sound (55 : Fin 128)) (range2151 z hz) (range2877 z hz)

theorem range3000 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3000 (u3000 z) :=
  Interval.neg (Block023.row_sound (56 : Fin 128)) (range2999 z hz)

theorem range3001 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3001 (u3001 z) :=
  Interval.add (Block023.row_sound (57 : Fin 128)) (range2998 z hz) (range3000 z hz)

theorem range3002 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3002 (u3002 z) :=
  Interval.mul (Block023.row_sound (58 : Fin 128)) (range2150 z hz) (range2967 z hz)

theorem range3003 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3003 (u3003 z) :=
  Interval.mul (Block023.row_sound (59 : Fin 128)) (range2151 z hz) (range2912 z hz)

theorem range3004 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3004 (u3004 z) :=
  Interval.neg (Block023.row_sound (60 : Fin 128)) (range3003 z hz)

theorem range3005 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3005 (u3005 z) :=
  Interval.add (Block023.row_sound (61 : Fin 128)) (range3002 z hz) (range3004 z hz)

theorem range3006 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3006 (u3006 z) :=
  Interval.add (Block023.row_sound (62 : Fin 128)) (range242 z hz) (range368 z hz)

theorem range3007 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3007 (u3007 z) :=
  Interval.add (Block023.row_sound (63 : Fin 128)) (range294 z hz) (range2188 z hz)

theorem range3008 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3008 (u3008 z) :=
  Interval.add (Block023.row_sound (64 : Fin 128)) (range99 z hz) (range2188 z hz)

theorem range3009 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3009 (u3009 z) :=
  Interval.mul (Block023.row_sound (65 : Fin 128)) (range3006 z hz) (range3008 z hz)

theorem range3010 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3010 (u3010 z) :=
  Interval.mul (Block023.row_sound (66 : Fin 128)) (range3007 z hz) (range2906 z hz)

theorem range3011 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3011 (u3011 z) :=
  Interval.neg (Block023.row_sound (67 : Fin 128)) (range3010 z hz)

theorem range3012 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3012 (u3012 z) :=
  Interval.add (Block023.row_sound (68 : Fin 128)) (range3009 z hz) (range3011 z hz)

theorem range3013 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3013 (u3013 z) :=
  Interval.add (Block023.row_sound (69 : Fin 128)) (range207 z hz) (range2991 z hz)

theorem range3014 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3014 (u3014 z) :=
  Interval.mul (Block023.row_sound (70 : Fin 128)) (range317 z hz) (range2992 z hz)

theorem range3015 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3015 (u3015 z) :=
  Interval.mul (Block023.row_sound (71 : Fin 128)) (range3013 z hz) (range2990 z hz)

theorem range3016 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3016 (u3016 z) :=
  Interval.neg (Block023.row_sound (72 : Fin 128)) (range3015 z hz)

theorem range3017 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3017 (u3017 z) :=
  Interval.add (Block023.row_sound (73 : Fin 128)) (range3014 z hz) (range3016 z hz)

theorem range3018 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3018 (u3018 z) :=
  Interval.mul (Block023.row_sound (74 : Fin 128)) (range317 z hz) (range2993 z hz)

theorem range3019 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3019 (u3019 z) :=
  Interval.mul (Block023.row_sound (75 : Fin 128)) (range3013 z hz) (range314 z hz)

theorem range3020 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3020 (u3020 z) :=
  Interval.neg (Block023.row_sound (76 : Fin 128)) (range3019 z hz)

theorem range3021 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3021 (u3021 z) :=
  Interval.add (Block023.row_sound (77 : Fin 128)) (range3018 z hz) (range3020 z hz)

theorem range3022 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3022 (u3022 z) :=
  Interval.add (Block023.row_sound (78 : Fin 128)) (range99 z hz) (range1882 z hz)

theorem range3023 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3023 (u3023 z) :=
  Interval.mul (Block023.row_sound (79 : Fin 128)) (range1890 z hz) (range3022 z hz)

theorem range3024 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3024 (u3024 z) :=
  Interval.add (Block023.row_sound (80 : Fin 128)) (range3023 z hz) (range2948 z hz)

theorem range3025 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3025 (u3025 z) :=
  Interval.add (Block023.row_sound (81 : Fin 128)) (range250 z hz) (range1233 z hz)

theorem range3026 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3026 (u3026 z) :=
  Interval.add (Block023.row_sound (82 : Fin 128)) (range254 z hz) (range1235 z hz)

theorem range3027 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3027 (u3027 z) :=
  Interval.mul (Block023.row_sound (83 : Fin 128)) (range1243 z hz) (range3026 z hz)

theorem range3028 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3028 (u3028 z) :=
  Interval.mul (Block023.row_sound (84 : Fin 128)) (range1244 z hz) (range3025 z hz)

theorem range3029 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3029 (u3029 z) :=
  Interval.neg (Block023.row_sound (85 : Fin 128)) (range3028 z hz)

theorem range3030 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3030 (u3030 z) :=
  Interval.add (Block023.row_sound (86 : Fin 128)) (range3027 z hz) (range3029 z hz)

theorem range3031 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3031 (u3031 z) :=
  Interval.mul (Block023.row_sound (87 : Fin 128)) (range3025 z hz) (range1236 z hz)

theorem range3032 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3032 (u3032 z) :=
  Interval.mul (Block023.row_sound (88 : Fin 128)) (range3026 z hz) (range1234 z hz)

theorem range3033 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3033 (u3033 z) :=
  Interval.neg (Block023.row_sound (89 : Fin 128)) (range3032 z hz)

theorem range3034 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3034 (u3034 z) :=
  Interval.add (Block023.row_sound (90 : Fin 128)) (range3031 z hz) (range3033 z hz)

theorem range3035 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3035 (u3035 z) :=
  Interval.add (Block023.row_sound (91 : Fin 128)) (range266 z hz) (range1233 z hz)

theorem range3036 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3036 (u3036 z) :=
  Interval.add (Block023.row_sound (92 : Fin 128)) (range270 z hz) (range1235 z hz)

theorem range3037 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3037 (u3037 z) :=
  Interval.mul (Block023.row_sound (93 : Fin 128)) (range1234 z hz) (range3036 z hz)

theorem range3038 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3038 (u3038 z) :=
  Interval.mul (Block023.row_sound (94 : Fin 128)) (range1236 z hz) (range3035 z hz)

theorem range3039 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3039 (u3039 z) :=
  Interval.neg (Block023.row_sound (95 : Fin 128)) (range3038 z hz)

theorem range3040 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3040 (u3040 z) :=
  Interval.add (Block023.row_sound (96 : Fin 128)) (range3037 z hz) (range3039 z hz)

theorem range3041 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3041 (u3041 z) :=
  Interval.add (Block023.row_sound (97 : Fin 128)) (range273 z hz) (range1233 z hz)

theorem range3042 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3042 (u3042 z) :=
  Interval.add (Block023.row_sound (98 : Fin 128)) (range276 z hz) (range1235 z hz)

theorem range3043 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3043 (u3043 z) :=
  Interval.mul (Block023.row_sound (99 : Fin 128)) (range3035 z hz) (range3042 z hz)

theorem range3044 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3044 (u3044 z) :=
  Interval.mul (Block023.row_sound (100 : Fin 128)) (range3036 z hz) (range3041 z hz)

theorem range3045 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3045 (u3045 z) :=
  Interval.neg (Block023.row_sound (101 : Fin 128)) (range3044 z hz)

theorem range3046 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3046 (u3046 z) :=
  Interval.add (Block023.row_sound (102 : Fin 128)) (range3043 z hz) (range3045 z hz)

theorem range3047 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3047 (u3047 z) :=
  Interval.add (Block023.row_sound (103 : Fin 128)) (range278 z hz) (range1233 z hz)

theorem range3048 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3048 (u3048 z) :=
  Interval.add (Block023.row_sound (104 : Fin 128)) (range280 z hz) (range1235 z hz)

theorem range3049 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3049 (u3049 z) :=
  Interval.mul (Block023.row_sound (105 : Fin 128)) (range3041 z hz) (range3048 z hz)

theorem range3050 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3050 (u3050 z) :=
  Interval.mul (Block023.row_sound (106 : Fin 128)) (range3042 z hz) (range3047 z hz)

theorem range3051 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3051 (u3051 z) :=
  Interval.neg (Block023.row_sound (107 : Fin 128)) (range3050 z hz)

theorem range3052 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3052 (u3052 z) :=
  Interval.add (Block023.row_sound (108 : Fin 128)) (range3049 z hz) (range3051 z hz)

theorem range3053 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3053 (u3053 z) :=
  Interval.add (Block023.row_sound (109 : Fin 128)) (range282 z hz) (range1233 z hz)

theorem range3054 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3054 (u3054 z) :=
  Interval.add (Block023.row_sound (110 : Fin 128)) (range284 z hz) (range1235 z hz)

theorem range3055 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3055 (u3055 z) :=
  Interval.mul (Block023.row_sound (111 : Fin 128)) (range3047 z hz) (range3054 z hz)

theorem range3056 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3056 (u3056 z) :=
  Interval.mul (Block023.row_sound (112 : Fin 128)) (range3048 z hz) (range3053 z hz)

theorem range3057 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3057 (u3057 z) :=
  Interval.neg (Block023.row_sound (113 : Fin 128)) (range3056 z hz)

theorem range3058 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3058 (u3058 z) :=
  Interval.add (Block023.row_sound (114 : Fin 128)) (range3055 z hz) (range3057 z hz)

theorem range3059 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3059 (u3059 z) :=
  Interval.add (Block023.row_sound (115 : Fin 128)) (range285 z hz) (range1235 z hz)

theorem range3060 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3060 (u3060 z) :=
  Interval.mul (Block023.row_sound (116 : Fin 128)) (range3053 z hz) (range3059 z hz)

theorem range3061 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3061 (u3061 z) :=
  Interval.mul (Block023.row_sound (117 : Fin 128)) (range3054 z hz) (range3053 z hz)

theorem range3062 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3062 (u3062 z) :=
  Interval.neg (Block023.row_sound (118 : Fin 128)) (range3061 z hz)

theorem range3063 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3063 (u3063 z) :=
  Interval.add (Block023.row_sound (119 : Fin 128)) (range3060 z hz) (range3062 z hz)

theorem range3064 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3064 (u3064 z) :=
  Interval.add (Block023.row_sound (120 : Fin 128)) (range286 z hz) (range1235 z hz)

theorem range3065 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3065 (u3065 z) :=
  Interval.mul (Block023.row_sound (121 : Fin 128)) (range3053 z hz) (range3064 z hz)

theorem range3066 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3066 (u3066 z) :=
  Interval.mul (Block023.row_sound (122 : Fin 128)) (range3059 z hz) (range3047 z hz)

theorem range3067 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3067 (u3067 z) :=
  Interval.neg (Block023.row_sound (123 : Fin 128)) (range3066 z hz)

theorem range3068 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3068 (u3068 z) :=
  Interval.add (Block023.row_sound (124 : Fin 128)) (range3065 z hz) (range3067 z hz)

theorem range3069 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3069 (u3069 z) :=
  Interval.add (Block023.row_sound (125 : Fin 128)) (range287 z hz) (range1233 z hz)

theorem range3070 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3070 (u3070 z) :=
  Interval.add (Block023.row_sound (126 : Fin 128)) (range288 z hz) (range1235 z hz)

theorem range3071 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3071 (u3071 z) :=
  Interval.mul (Block023.row_sound (127 : Fin 128)) (range3047 z hz) (range3070 z hz)

end DiskCovering.N27.Upper.Circuit
