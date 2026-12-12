module

public import DiskCovering.N27.Upper.Ranges.Part02
meta import DiskCovering.N27.Upper.Ranges.Part02
public import DiskCovering.N27.Upper.RangeData.Part01
meta import DiskCovering.N27.Upper.RangeData.Part01
public import DiskCovering.N27.Upper.RangeData.Part02
meta import DiskCovering.N27.Upper.RangeData.Part02

@[expose] public section

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b1152 b1153 b1154 b117 b1233 b1234 b1235 b1236 b1243 b1244 b1799 b1807 b1809 b181 b1815 b1816 b185 b1880 b1882 b1890 b1891 b1910 b207 b2109 b2150 b2151 b2188 b242 b250 b254 b266 b270 b273 b276 b278 b280 b282 b284 b285 b286 b287 b2877 b288 b2884 b2906 b2908 b2912 b2918 b2919 b2928 b2934 b2935 b294 b2944 b2945 b2946 b2947 b2948 b2949 b2950 b2951 b2952 b2953 b2954 b2955 b2956 b2957 b2958 b2959 b2960 b2961 b2962 b2963 b2964 b2965 b2966 b2967 b2968 b2969 b2970 b2971 b2972 b2973 b2974 b2975 b2976 b2977 b2978 b2979 b2980 b2981 b2982 b2983 b2984 b2985 b2986 b2987 b2988 b2989 b2990 b2991 b2992 b2993 b2994 b2995 b2996 b2997 b2998 b2999 b3000 b3001 b3002 b3003 b3004 b3005 b3006 b3007 b3008 b3009 b3010 b3011 b3012 b3013 b3014 b3015 b3016 b3017 b3018 b3019 b3020 b3021 b3022 b3023 b3024 b3025 b3026 b3027 b3028 b3029 b3030 b3031 b3032 b3033 b3034 b3035 b3036 b3037 b3038 b3039 b3040 b3041 b3042 b3043 b3044 b3045 b3046 b3047 b3048 b3049 b3050 b3051 b3052 b3053 b3054 b3055 b3056 b3057 b3058 b3059 b3060 b3061 b3062 b3063 b3064 b3065 b3066 b3067 b3068 b3069 b3070 b3071 b313 b314 b317 b368 b372 b373 b95 b99)
open DiskCovering.N27.Upper.Circuit (u2944 u2945 u2946 u2947 u2948 u2949 u2950 u2951 u2952 u2953 u2954 u2955 u2956 u2957 u2958 u2959 u2960 u2961 u2962 u2963 u2964 u2965 u2966 u2967 u2968 u2969 u2970 u2971 u2972 u2973 u2974 u2975 u2976 u2977 u2978 u2979 u2980 u2981 u2982 u2983 u2984 u2985 u2986 u2987 u2988 u2989 u2990 u2991 u2992 u2993 u2994 u2995 u2996 u2997 u2998 u2999 u3000 u3001 u3002 u3003 u3004 u3005 u3006 u3007 u3008 u3009 u3010 u3011 u3012 u3013 u3014 u3015 u3016 u3017 u3018 u3019 u3020 u3021 u3022 u3023 u3024 u3025 u3026 u3027 u3028 u3029 u3030 u3031 u3032 u3033 u3034 u3035 u3036 u3037 u3038 u3039 u3040 u3041 u3042 u3043 u3044 u3045 u3046 u3047 u3048 u3049 u3050 u3051 u3052 u3053 u3054 u3055 u3056 u3057 u3058 u3059 u3060 u3061 u3062 u3063 u3064 u3065 u3066 u3067 u3068 u3069 u3070 u3071)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block023

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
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
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block023

theorem range2944 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2944 (u2944 z) :=
  Exact.Interval.add (Block023.row_sound (0 : Fin 128)) (range95 z hz) (range1880 z hz)

theorem range2945 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2945 (u2945 z) :=
  Exact.Interval.add (Block023.row_sound (1 : Fin 128)) (range117 z hz) (range1882 z hz)

theorem range2946 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2946 (u2946 z) :=
  Exact.Interval.mul (Block023.row_sound (2 : Fin 128)) (range1890 z hz) (range2945 z hz)

theorem range2947 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2947 (u2947 z) :=
  Exact.Interval.mul (Block023.row_sound (3 : Fin 128)) (range1891 z hz) (range2944 z hz)

theorem range2948 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2948 (u2948 z) :=
  Exact.Interval.neg (Block023.row_sound (4 : Fin 128)) (range2947 z hz)

theorem range2949 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2949 (u2949 z) :=
  Exact.Interval.add (Block023.row_sound (5 : Fin 128)) (range2946 z hz) (range2948 z hz)

theorem range2950 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2950 (u2950 z) :=
  Exact.Interval.mul (Block023.row_sound (6 : Fin 128)) (range372 z hz) (range2935 z hz)

theorem range2951 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2951 (u2951 z) :=
  Exact.Interval.mul (Block023.row_sound (7 : Fin 128)) (range373 z hz) (range2934 z hz)

theorem range2952 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2952 (u2952 z) :=
  Exact.Interval.neg (Block023.row_sound (8 : Fin 128)) (range2951 z hz)

theorem range2953 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2953 (u2953 z) :=
  Exact.Interval.add (Block023.row_sound (9 : Fin 128)) (range2950 z hz) (range2952 z hz)

theorem range2954 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2954 (u2954 z) :=
  Exact.Interval.mul (Block023.row_sound (10 : Fin 128)) (range373 z hz) (range2906 z hz)

theorem range2955 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2955 (u2955 z) :=
  Exact.Interval.neg (Block023.row_sound (11 : Fin 128)) (range2954 z hz)

theorem range2956 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2956 (u2956 z) :=
  Exact.Interval.add (Block023.row_sound (12 : Fin 128)) (range2908 z hz) (range2955 z hz)

theorem range2957 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2957 (u2957 z) :=
  Exact.Interval.add (Block023.row_sound (13 : Fin 128)) (range117 z hz) (range1807 z hz)

theorem range2958 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2958 (u2958 z) :=
  Exact.Interval.mul (Block023.row_sound (14 : Fin 128)) (range1815 z hz) (range2957 z hz)

theorem range2959 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2959 (u2959 z) :=
  Exact.Interval.mul (Block023.row_sound (15 : Fin 128)) (range1816 z hz) (range2912 z hz)

theorem range2960 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2960 (u2960 z) :=
  Exact.Interval.neg (Block023.row_sound (16 : Fin 128)) (range2959 z hz)

theorem range2961 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2961 (u2961 z) :=
  Exact.Interval.add (Block023.row_sound (17 : Fin 128)) (range2958 z hz) (range2960 z hz)

theorem range2962 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2962 (u2962 z) :=
  Exact.Interval.add (Block023.row_sound (18 : Fin 128)) (range294 z hz) (range2109 z hz)

theorem range2963 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2963 (u2963 z) :=
  Exact.Interval.mul (Block023.row_sound (19 : Fin 128)) (range2877 z hz) (range2884 z hz)

theorem range2964 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2964 (u2964 z) :=
  Exact.Interval.mul (Block023.row_sound (20 : Fin 128)) (range2962 z hz) (range1809 z hz)

theorem range2965 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2965 (u2965 z) :=
  Exact.Interval.neg (Block023.row_sound (21 : Fin 128)) (range2964 z hz)

theorem range2966 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2966 (u2966 z) :=
  Exact.Interval.add (Block023.row_sound (22 : Fin 128)) (range2963 z hz) (range2965 z hz)

theorem range2967 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2967 (u2967 z) :=
  Exact.Interval.add (Block023.row_sound (23 : Fin 128)) (range99 z hz) (range2109 z hz)

theorem range2968 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2968 (u2968 z) :=
  Exact.Interval.mul (Block023.row_sound (24 : Fin 128)) (range2877 z hz) (range2967 z hz)

theorem range2969 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2969 (u2969 z) :=
  Exact.Interval.mul (Block023.row_sound (25 : Fin 128)) (range2962 z hz) (range2912 z hz)

theorem range2970 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2970 (u2970 z) :=
  Exact.Interval.neg (Block023.row_sound (26 : Fin 128)) (range2969 z hz)

theorem range2971 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2971 (u2971 z) :=
  Exact.Interval.add (Block023.row_sound (27 : Fin 128)) (range2968 z hz) (range2970 z hz)

theorem range2972 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2972 (u2972 z) :=
  Exact.Interval.add (Block023.row_sound (28 : Fin 128)) (range99 z hz) (range1153 z hz)

theorem range2973 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2973 (u2973 z) :=
  Exact.Interval.mul (Block023.row_sound (29 : Fin 128)) (range1152 z hz) (range2972 z hz)

theorem range2974 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2974 (u2974 z) :=
  Exact.Interval.mul (Block023.row_sound (30 : Fin 128)) (range1154 z hz) (range2928 z hz)

theorem range2975 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2975 (u2975 z) :=
  Exact.Interval.neg (Block023.row_sound (31 : Fin 128)) (range2974 z hz)

theorem range2976 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2976 (u2976 z) :=
  Exact.Interval.add (Block023.row_sound (32 : Fin 128)) (range2973 z hz) (range2975 z hz)

theorem range2977 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2977 (u2977 z) :=
  Exact.Interval.add (Block023.row_sound (33 : Fin 128)) (range99 z hz) (range1235 z hz)

theorem range2978 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2978 (u2978 z) :=
  Exact.Interval.mul (Block023.row_sound (34 : Fin 128)) (range1799 z hz) (range2977 z hz)

theorem range2979 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2979 (u2979 z) :=
  Exact.Interval.mul (Block023.row_sound (35 : Fin 128)) (range1910 z hz) (range2918 z hz)

theorem range2980 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2980 (u2980 z) :=
  Exact.Interval.neg (Block023.row_sound (36 : Fin 128)) (range2979 z hz)

theorem range2981 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2981 (u2981 z) :=
  Exact.Interval.add (Block023.row_sound (37 : Fin 128)) (range2978 z hz) (range2980 z hz)

theorem range2982 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2982 (u2982 z) :=
  Exact.Interval.mul (Block023.row_sound (38 : Fin 128)) (range2918 z hz) (range1910 z hz)

theorem range2983 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2983 (u2983 z) :=
  Exact.Interval.mul (Block023.row_sound (39 : Fin 128)) (range2919 z hz) (range1799 z hz)

theorem range2984 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2984 (u2984 z) :=
  Exact.Interval.neg (Block023.row_sound (40 : Fin 128)) (range2983 z hz)

theorem range2985 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2985 (u2985 z) :=
  Exact.Interval.add (Block023.row_sound (41 : Fin 128)) (range2982 z hz) (range2984 z hz)

theorem range2986 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2986 (u2986 z) :=
  Exact.Interval.mul (Block023.row_sound (42 : Fin 128)) (range2918 z hz) (range2977 z hz)

theorem range2987 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2987 (u2987 z) :=
  Exact.Interval.mul (Block023.row_sound (43 : Fin 128)) (range2919 z hz) (range2918 z hz)

theorem range2988 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2988 (u2988 z) :=
  Exact.Interval.neg (Block023.row_sound (44 : Fin 128)) (range2987 z hz)

theorem range2989 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2989 (u2989 z) :=
  Exact.Interval.add (Block023.row_sound (45 : Fin 128)) (range2986 z hz) (range2988 z hz)

theorem range2990 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2990 (u2990 z) :=
  Exact.Interval.add (Block023.row_sound (46 : Fin 128)) (range181 z hz) (range313 z hz)

theorem range2991 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2991 (u2991 z) :=
  Exact.Interval.neg (Block023.row_sound (47 : Fin 128)) (range117 z hz)

theorem range2992 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2992 (u2992 z) :=
  Exact.Interval.add (Block023.row_sound (48 : Fin 128)) (range185 z hz) (range2991 z hz)

theorem range2993 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2993 (u2993 z) :=
  Exact.Interval.add (Block023.row_sound (49 : Fin 128)) (range99 z hz) (range2991 z hz)

theorem range2994 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2994 (u2994 z) :=
  Exact.Interval.mul (Block023.row_sound (50 : Fin 128)) (range2990 z hz) (range2993 z hz)

theorem range2995 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2995 (u2995 z) :=
  Exact.Interval.mul (Block023.row_sound (51 : Fin 128)) (range2992 z hz) (range314 z hz)

theorem range2996 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2996 (u2996 z) :=
  Exact.Interval.neg (Block023.row_sound (52 : Fin 128)) (range2995 z hz)

theorem range2997 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2997 (u2997 z) :=
  Exact.Interval.add (Block023.row_sound (53 : Fin 128)) (range2994 z hz) (range2996 z hz)

theorem range2998 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2998 (u2998 z) :=
  Exact.Interval.mul (Block023.row_sound (54 : Fin 128)) (range2150 z hz) (range2962 z hz)

theorem range2999 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2999 (u2999 z) :=
  Exact.Interval.mul (Block023.row_sound (55 : Fin 128)) (range2151 z hz) (range2877 z hz)

theorem range3000 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3000 (u3000 z) :=
  Exact.Interval.neg (Block023.row_sound (56 : Fin 128)) (range2999 z hz)

theorem range3001 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3001 (u3001 z) :=
  Exact.Interval.add (Block023.row_sound (57 : Fin 128)) (range2998 z hz) (range3000 z hz)

theorem range3002 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3002 (u3002 z) :=
  Exact.Interval.mul (Block023.row_sound (58 : Fin 128)) (range2150 z hz) (range2967 z hz)

theorem range3003 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3003 (u3003 z) :=
  Exact.Interval.mul (Block023.row_sound (59 : Fin 128)) (range2151 z hz) (range2912 z hz)

theorem range3004 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3004 (u3004 z) :=
  Exact.Interval.neg (Block023.row_sound (60 : Fin 128)) (range3003 z hz)

theorem range3005 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3005 (u3005 z) :=
  Exact.Interval.add (Block023.row_sound (61 : Fin 128)) (range3002 z hz) (range3004 z hz)

theorem range3006 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3006 (u3006 z) :=
  Exact.Interval.add (Block023.row_sound (62 : Fin 128)) (range242 z hz) (range368 z hz)

theorem range3007 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3007 (u3007 z) :=
  Exact.Interval.add (Block023.row_sound (63 : Fin 128)) (range294 z hz) (range2188 z hz)

theorem range3008 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3008 (u3008 z) :=
  Exact.Interval.add (Block023.row_sound (64 : Fin 128)) (range99 z hz) (range2188 z hz)

theorem range3009 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3009 (u3009 z) :=
  Exact.Interval.mul (Block023.row_sound (65 : Fin 128)) (range3006 z hz) (range3008 z hz)

theorem range3010 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3010 (u3010 z) :=
  Exact.Interval.mul (Block023.row_sound (66 : Fin 128)) (range3007 z hz) (range2906 z hz)

theorem range3011 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3011 (u3011 z) :=
  Exact.Interval.neg (Block023.row_sound (67 : Fin 128)) (range3010 z hz)

theorem range3012 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3012 (u3012 z) :=
  Exact.Interval.add (Block023.row_sound (68 : Fin 128)) (range3009 z hz) (range3011 z hz)

theorem range3013 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3013 (u3013 z) :=
  Exact.Interval.add (Block023.row_sound (69 : Fin 128)) (range207 z hz) (range2991 z hz)

theorem range3014 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3014 (u3014 z) :=
  Exact.Interval.mul (Block023.row_sound (70 : Fin 128)) (range317 z hz) (range2992 z hz)

theorem range3015 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3015 (u3015 z) :=
  Exact.Interval.mul (Block023.row_sound (71 : Fin 128)) (range3013 z hz) (range2990 z hz)

theorem range3016 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3016 (u3016 z) :=
  Exact.Interval.neg (Block023.row_sound (72 : Fin 128)) (range3015 z hz)

theorem range3017 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3017 (u3017 z) :=
  Exact.Interval.add (Block023.row_sound (73 : Fin 128)) (range3014 z hz) (range3016 z hz)

theorem range3018 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3018 (u3018 z) :=
  Exact.Interval.mul (Block023.row_sound (74 : Fin 128)) (range317 z hz) (range2993 z hz)

theorem range3019 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3019 (u3019 z) :=
  Exact.Interval.mul (Block023.row_sound (75 : Fin 128)) (range3013 z hz) (range314 z hz)

theorem range3020 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3020 (u3020 z) :=
  Exact.Interval.neg (Block023.row_sound (76 : Fin 128)) (range3019 z hz)

theorem range3021 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3021 (u3021 z) :=
  Exact.Interval.add (Block023.row_sound (77 : Fin 128)) (range3018 z hz) (range3020 z hz)

theorem range3022 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3022 (u3022 z) :=
  Exact.Interval.add (Block023.row_sound (78 : Fin 128)) (range99 z hz) (range1882 z hz)

theorem range3023 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3023 (u3023 z) :=
  Exact.Interval.mul (Block023.row_sound (79 : Fin 128)) (range1890 z hz) (range3022 z hz)

theorem range3024 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3024 (u3024 z) :=
  Exact.Interval.add (Block023.row_sound (80 : Fin 128)) (range3023 z hz) (range2948 z hz)

theorem range3025 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3025 (u3025 z) :=
  Exact.Interval.add (Block023.row_sound (81 : Fin 128)) (range250 z hz) (range1233 z hz)

theorem range3026 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3026 (u3026 z) :=
  Exact.Interval.add (Block023.row_sound (82 : Fin 128)) (range254 z hz) (range1235 z hz)

theorem range3027 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3027 (u3027 z) :=
  Exact.Interval.mul (Block023.row_sound (83 : Fin 128)) (range1243 z hz) (range3026 z hz)

theorem range3028 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3028 (u3028 z) :=
  Exact.Interval.mul (Block023.row_sound (84 : Fin 128)) (range1244 z hz) (range3025 z hz)

theorem range3029 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3029 (u3029 z) :=
  Exact.Interval.neg (Block023.row_sound (85 : Fin 128)) (range3028 z hz)

theorem range3030 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3030 (u3030 z) :=
  Exact.Interval.add (Block023.row_sound (86 : Fin 128)) (range3027 z hz) (range3029 z hz)

theorem range3031 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3031 (u3031 z) :=
  Exact.Interval.mul (Block023.row_sound (87 : Fin 128)) (range3025 z hz) (range1236 z hz)

theorem range3032 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3032 (u3032 z) :=
  Exact.Interval.mul (Block023.row_sound (88 : Fin 128)) (range3026 z hz) (range1234 z hz)

theorem range3033 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3033 (u3033 z) :=
  Exact.Interval.neg (Block023.row_sound (89 : Fin 128)) (range3032 z hz)

theorem range3034 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3034 (u3034 z) :=
  Exact.Interval.add (Block023.row_sound (90 : Fin 128)) (range3031 z hz) (range3033 z hz)

theorem range3035 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3035 (u3035 z) :=
  Exact.Interval.add (Block023.row_sound (91 : Fin 128)) (range266 z hz) (range1233 z hz)

theorem range3036 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3036 (u3036 z) :=
  Exact.Interval.add (Block023.row_sound (92 : Fin 128)) (range270 z hz) (range1235 z hz)

theorem range3037 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3037 (u3037 z) :=
  Exact.Interval.mul (Block023.row_sound (93 : Fin 128)) (range1234 z hz) (range3036 z hz)

theorem range3038 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3038 (u3038 z) :=
  Exact.Interval.mul (Block023.row_sound (94 : Fin 128)) (range1236 z hz) (range3035 z hz)

theorem range3039 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3039 (u3039 z) :=
  Exact.Interval.neg (Block023.row_sound (95 : Fin 128)) (range3038 z hz)

theorem range3040 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3040 (u3040 z) :=
  Exact.Interval.add (Block023.row_sound (96 : Fin 128)) (range3037 z hz) (range3039 z hz)

theorem range3041 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3041 (u3041 z) :=
  Exact.Interval.add (Block023.row_sound (97 : Fin 128)) (range273 z hz) (range1233 z hz)

theorem range3042 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3042 (u3042 z) :=
  Exact.Interval.add (Block023.row_sound (98 : Fin 128)) (range276 z hz) (range1235 z hz)

theorem range3043 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3043 (u3043 z) :=
  Exact.Interval.mul (Block023.row_sound (99 : Fin 128)) (range3035 z hz) (range3042 z hz)

theorem range3044 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3044 (u3044 z) :=
  Exact.Interval.mul (Block023.row_sound (100 : Fin 128)) (range3036 z hz) (range3041 z hz)

theorem range3045 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3045 (u3045 z) :=
  Exact.Interval.neg (Block023.row_sound (101 : Fin 128)) (range3044 z hz)

theorem range3046 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3046 (u3046 z) :=
  Exact.Interval.add (Block023.row_sound (102 : Fin 128)) (range3043 z hz) (range3045 z hz)

theorem range3047 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3047 (u3047 z) :=
  Exact.Interval.add (Block023.row_sound (103 : Fin 128)) (range278 z hz) (range1233 z hz)

theorem range3048 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3048 (u3048 z) :=
  Exact.Interval.add (Block023.row_sound (104 : Fin 128)) (range280 z hz) (range1235 z hz)

theorem range3049 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3049 (u3049 z) :=
  Exact.Interval.mul (Block023.row_sound (105 : Fin 128)) (range3041 z hz) (range3048 z hz)

theorem range3050 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3050 (u3050 z) :=
  Exact.Interval.mul (Block023.row_sound (106 : Fin 128)) (range3042 z hz) (range3047 z hz)

theorem range3051 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3051 (u3051 z) :=
  Exact.Interval.neg (Block023.row_sound (107 : Fin 128)) (range3050 z hz)

theorem range3052 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3052 (u3052 z) :=
  Exact.Interval.add (Block023.row_sound (108 : Fin 128)) (range3049 z hz) (range3051 z hz)

theorem range3053 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3053 (u3053 z) :=
  Exact.Interval.add (Block023.row_sound (109 : Fin 128)) (range282 z hz) (range1233 z hz)

theorem range3054 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3054 (u3054 z) :=
  Exact.Interval.add (Block023.row_sound (110 : Fin 128)) (range284 z hz) (range1235 z hz)

theorem range3055 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3055 (u3055 z) :=
  Exact.Interval.mul (Block023.row_sound (111 : Fin 128)) (range3047 z hz) (range3054 z hz)

theorem range3056 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3056 (u3056 z) :=
  Exact.Interval.mul (Block023.row_sound (112 : Fin 128)) (range3048 z hz) (range3053 z hz)

theorem range3057 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3057 (u3057 z) :=
  Exact.Interval.neg (Block023.row_sound (113 : Fin 128)) (range3056 z hz)

theorem range3058 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3058 (u3058 z) :=
  Exact.Interval.add (Block023.row_sound (114 : Fin 128)) (range3055 z hz) (range3057 z hz)

theorem range3059 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3059 (u3059 z) :=
  Exact.Interval.add (Block023.row_sound (115 : Fin 128)) (range285 z hz) (range1235 z hz)

theorem range3060 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3060 (u3060 z) :=
  Exact.Interval.mul (Block023.row_sound (116 : Fin 128)) (range3053 z hz) (range3059 z hz)

theorem range3061 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3061 (u3061 z) :=
  Exact.Interval.mul (Block023.row_sound (117 : Fin 128)) (range3054 z hz) (range3053 z hz)

theorem range3062 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3062 (u3062 z) :=
  Exact.Interval.neg (Block023.row_sound (118 : Fin 128)) (range3061 z hz)

theorem range3063 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3063 (u3063 z) :=
  Exact.Interval.add (Block023.row_sound (119 : Fin 128)) (range3060 z hz) (range3062 z hz)

theorem range3064 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3064 (u3064 z) :=
  Exact.Interval.add (Block023.row_sound (120 : Fin 128)) (range286 z hz) (range1235 z hz)

theorem range3065 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3065 (u3065 z) :=
  Exact.Interval.mul (Block023.row_sound (121 : Fin 128)) (range3053 z hz) (range3064 z hz)

theorem range3066 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3066 (u3066 z) :=
  Exact.Interval.mul (Block023.row_sound (122 : Fin 128)) (range3059 z hz) (range3047 z hz)

theorem range3067 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3067 (u3067 z) :=
  Exact.Interval.neg (Block023.row_sound (123 : Fin 128)) (range3066 z hz)

theorem range3068 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3068 (u3068 z) :=
  Exact.Interval.add (Block023.row_sound (124 : Fin 128)) (range3065 z hz) (range3067 z hz)

theorem range3069 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3069 (u3069 z) :=
  Exact.Interval.add (Block023.row_sound (125 : Fin 128)) (range287 z hz) (range1233 z hz)

theorem range3070 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3070 (u3070 z) :=
  Exact.Interval.add (Block023.row_sound (126 : Fin 128)) (range288 z hz) (range1235 z hz)

theorem range3071 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3071 (u3071 z) :=
  Exact.Interval.mul (Block023.row_sound (127 : Fin 128)) (range3047 z hz) (range3070 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b110 b114 b1234 b1235 b124 b1243 b128 b136 b139 b141 b185 b198 b200 b201 b2079 b2080 b2254 b2255 b2301 b235 b238 b2392 b2399 b2400 b242 b2447 b2448 b2449 b2499 b2506 b2560 b2604 b2690 b2697 b2698 b2741 b2742 b2743 b2798 b2806 b2861 b2862 b289 b290 b292 b294 b2990 b2991 b3013 b3025 b3035 b3064 b3069 b3070 b3071 b3072 b3073 b3074 b3075 b3076 b3077 b3078 b3079 b3080 b3081 b3082 b3083 b3084 b3085 b3086 b3087 b3088 b3089 b3090 b3091 b3092 b3093 b3094 b3095 b3096 b3097 b3098 b3099 b3100 b3101 b3102 b3103 b3104 b3105 b3106 b3107 b3108 b3109 b3110 b3111 b3112 b3113 b3114 b3115 b3116 b3117 b3118 b3119 b3120 b3121 b3122 b3123 b3124 b3125 b3126 b3127 b3128 b3129 b313 b3130 b3131 b3132 b3133 b3134 b3135 b3136 b3137 b3138 b3139 b314 b3140 b3141 b3142 b3143 b3144 b3145 b3146 b3147 b3148 b3149 b315 b3150 b3151 b3152 b3153 b3154 b3155 b3156 b3157 b3158 b3159 b316 b3160 b3161 b3162 b3163 b3164 b3165 b3166 b3167 b3168 b3169 b317 b3170 b3171 b3172 b3173 b3174 b3175 b3176 b3177 b3178 b3179 b318 b3180 b3181 b3182 b3183 b3184 b3185 b3186 b3187 b3188 b3189 b3190 b3191 b3192 b3193 b3194 b3195 b3196 b3197 b3198 b3199 b406 b407 b454 b455 b504 b538 b539 b580 b581 b617 b651 b652 b685 b687 b688 b689 b728 b729 b730 b731 b768 b769 b770 b771 b808 b809 b846 b847 b848 b849 b882 b883 b915)
open DiskCovering.N27.Upper.Circuit (u3072 u3073 u3074 u3075 u3076 u3077 u3078 u3079 u3080 u3081 u3082 u3083 u3084 u3085 u3086 u3087 u3088 u3089 u3090 u3091 u3092 u3093 u3094 u3095 u3096 u3097 u3098 u3099 u3100 u3101 u3102 u3103 u3104 u3105 u3106 u3107 u3108 u3109 u3110 u3111 u3112 u3113 u3114 u3115 u3116 u3117 u3118 u3119 u3120 u3121 u3122 u3123 u3124 u3125 u3126 u3127 u3128 u3129 u3130 u3131 u3132 u3133 u3134 u3135 u3136 u3137 u3138 u3139 u3140 u3141 u3142 u3143 u3144 u3145 u3146 u3147 u3148 u3149 u3150 u3151 u3152 u3153 u3154 u3155 u3156 u3157 u3158 u3159 u3160 u3161 u3162 u3163 u3164 u3165 u3166 u3167 u3168 u3169 u3170 u3171 u3172 u3173 u3174 u3175 u3176 u3177 u3178 u3179 u3180 u3181 u3182 u3183 u3184 u3185 u3186 u3187 u3188 u3189 u3190 u3191 u3192 u3193 u3194 u3195 u3196 u3197 u3198 u3199)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block024

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul b3064 b3069 b3072,
  .neg b3072 b3073,
  .add b3071 b3073 b3074,
  .add b289 b1235 b3075,
  .mul b3069 b3075 b3076,
  .mul b3070 b3035 b3077,
  .neg b3077 b3078,
  .add b3076 b3078 b3079,
  .add b290 b1235 b3080,
  .mul b3035 b3080 b3081,
  .mul b3075 b1234 b3082,
  .neg b3082 b3083,
  .add b3081 b3083 b3084,
  .add b292 b1235 b3085,
  .mul b1234 b3085 b3086,
  .mul b3080 b3025 b3087,
  .neg b3087 b3088,
  .add b3086 b3088 b3089,
  .add b294 b1235 b3090,
  .mul b3025 b3090 b3091,
  .mul b3085 b1243 b3092,
  .neg b3092 b3093,
  .add b3091 b3093 b3094,
  .add b185 b315 b3095,
  .add b124 b313 b3096,
  .add b141 b315 b3097,
  .mul b2990 b3097 b3098,
  .mul b3095 b3096 b3099,
  .neg b3099 b3100,
  .add b3098 b3100 b3101,
  .mul b317 b3095 b3102,
  .mul b318 b2990 b3103,
  .neg b3103 b3104,
  .add b3102 b3104 b3105,
  .add b128 b2991 b3106,
  .add b198 b2991 b3107,
  .mul b3096 b3107 b3108,
  .mul b3106 b2990 b3109,
  .neg b3109 b3110,
  .add b3108 b3110 b3111,
  .mul b2990 b3013 b3112,
  .mul b3107 b317 b3113,
  .neg b3113 b3114,
  .add b3112 b3114 b3115,
  .mul b406 b2862 b3116,
  .mul b407 b2861 b3117,
  .neg b3117 b3118,
  .add b3116 b3118 b3119,
  .add b110 b2798 b3120,
  .mul b2301 b2806 b3121,
  .mul b3120 b617 b3122,
  .neg b3122 b3123,
  .add b3121 b3123 b3124,
  .mul b454 b2742 b3125,
  .mul b455 b2741 b3126,
  .neg b3126 b3127,
  .add b3125 b3127 b3128,
  .add b136 b2690 b3129,
  .add b200 b2690 b3130,
  .mul b2449 b3130 b3131,
  .mul b3129 b2447 b3132,
  .neg b3132 b3133,
  .add b3131 b3133 b3134,
  .mul b2447 b2698 b3135,
  .mul b3130 b2697 b3136,
  .neg b3136 b3137,
  .add b3135 b3137 b3138,
  .mul b538 b2560 b3139,
  .mul b539 b538 b3140,
  .neg b3140 b3141,
  .add b3139 b3141 b3142,
  .add b114 b2499 b3143,
  .mul b2604 b2506 b3144,
  .mul b3143 b504 b3145,
  .neg b3145 b3146,
  .add b3144 b3146 b3147,
  .mul b580 b2448 b3148,
  .mul b581 b2447 b3149,
  .neg b3149 b3150,
  .add b3148 b3150 b3151,
  .add b139 b2392 b3152,
  .add b201 b2392 b3153,
  .mul b2743 b3153 b3154,
  .mul b3152 b2741 b3155,
  .neg b3155 b3156,
  .add b3154 b3156 b3157,
  .mul b2741 b2400 b3158,
  .mul b3153 b2399 b3159,
  .neg b3159 b3160,
  .add b3158 b3160 b3161,
  .mul b651 b2255 b3162,
  .mul b652 b2254 b3163,
  .neg b3163 b3164,
  .add b3162 b3164 b3165,
  .mul b730 b687 b3166,
  .mul b731 b685 b3167,
  .neg b3167 b3168,
  .add b3166 b3168 b3169,
  .mul b688 b769 b3170,
  .mul b689 b768 b3171,
  .neg b3171 b3172,
  .add b3170 b3172 b3173,
  .mul b770 b729 b3174,
  .mul b771 b728 b3175,
  .neg b3175 b3176,
  .add b3174 b3176 b3177,
  .mul b848 b2080 b3178,
  .mul b849 b2079 b3179,
  .neg b3179 b3180,
  .add b3178 b3180 b3181,
  .mul b808 b847 b3182,
  .mul b809 b846 b3183,
  .neg b3183 b3184,
  .add b3182 b3184 b3185,
  .mul b882 b915 b3186,
  .mul b883 b882 b3187,
  .neg b3187 b3188,
  .add b3186 b3188 b3189,
  .add b235 b313 b3190,
  .add b238 b315 b3191,
  .mul b3190 b316 b3192,
  .mul b3191 b314 b3193,
  .neg b3193 b3194,
  .add b3192 b3194 b3195,
  .add b242 b313 b3196,
  .add b294 b315 b3197,
  .mul b3196 b3191 b3198,
  .mul b3197 b3190 b3199]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block024

theorem range3072 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3072 (u3072 z) :=
  Exact.Interval.mul (Block024.row_sound (0 : Fin 128)) (range3064 z hz) (range3069 z hz)

theorem range3073 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3073 (u3073 z) :=
  Exact.Interval.neg (Block024.row_sound (1 : Fin 128)) (range3072 z hz)

theorem range3074 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3074 (u3074 z) :=
  Exact.Interval.add (Block024.row_sound (2 : Fin 128)) (range3071 z hz) (range3073 z hz)

theorem range3075 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3075 (u3075 z) :=
  Exact.Interval.add (Block024.row_sound (3 : Fin 128)) (range289 z hz) (range1235 z hz)

theorem range3076 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3076 (u3076 z) :=
  Exact.Interval.mul (Block024.row_sound (4 : Fin 128)) (range3069 z hz) (range3075 z hz)

theorem range3077 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3077 (u3077 z) :=
  Exact.Interval.mul (Block024.row_sound (5 : Fin 128)) (range3070 z hz) (range3035 z hz)

theorem range3078 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3078 (u3078 z) :=
  Exact.Interval.neg (Block024.row_sound (6 : Fin 128)) (range3077 z hz)

theorem range3079 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3079 (u3079 z) :=
  Exact.Interval.add (Block024.row_sound (7 : Fin 128)) (range3076 z hz) (range3078 z hz)

theorem range3080 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3080 (u3080 z) :=
  Exact.Interval.add (Block024.row_sound (8 : Fin 128)) (range290 z hz) (range1235 z hz)

theorem range3081 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3081 (u3081 z) :=
  Exact.Interval.mul (Block024.row_sound (9 : Fin 128)) (range3035 z hz) (range3080 z hz)

theorem range3082 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3082 (u3082 z) :=
  Exact.Interval.mul (Block024.row_sound (10 : Fin 128)) (range3075 z hz) (range1234 z hz)

theorem range3083 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3083 (u3083 z) :=
  Exact.Interval.neg (Block024.row_sound (11 : Fin 128)) (range3082 z hz)

theorem range3084 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3084 (u3084 z) :=
  Exact.Interval.add (Block024.row_sound (12 : Fin 128)) (range3081 z hz) (range3083 z hz)

theorem range3085 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3085 (u3085 z) :=
  Exact.Interval.add (Block024.row_sound (13 : Fin 128)) (range292 z hz) (range1235 z hz)

theorem range3086 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3086 (u3086 z) :=
  Exact.Interval.mul (Block024.row_sound (14 : Fin 128)) (range1234 z hz) (range3085 z hz)

theorem range3087 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3087 (u3087 z) :=
  Exact.Interval.mul (Block024.row_sound (15 : Fin 128)) (range3080 z hz) (range3025 z hz)

theorem range3088 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3088 (u3088 z) :=
  Exact.Interval.neg (Block024.row_sound (16 : Fin 128)) (range3087 z hz)

theorem range3089 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3089 (u3089 z) :=
  Exact.Interval.add (Block024.row_sound (17 : Fin 128)) (range3086 z hz) (range3088 z hz)

theorem range3090 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3090 (u3090 z) :=
  Exact.Interval.add (Block024.row_sound (18 : Fin 128)) (range294 z hz) (range1235 z hz)

theorem range3091 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3091 (u3091 z) :=
  Exact.Interval.mul (Block024.row_sound (19 : Fin 128)) (range3025 z hz) (range3090 z hz)

theorem range3092 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3092 (u3092 z) :=
  Exact.Interval.mul (Block024.row_sound (20 : Fin 128)) (range3085 z hz) (range1243 z hz)

theorem range3093 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3093 (u3093 z) :=
  Exact.Interval.neg (Block024.row_sound (21 : Fin 128)) (range3092 z hz)

theorem range3094 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3094 (u3094 z) :=
  Exact.Interval.add (Block024.row_sound (22 : Fin 128)) (range3091 z hz) (range3093 z hz)

theorem range3095 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3095 (u3095 z) :=
  Exact.Interval.add (Block024.row_sound (23 : Fin 128)) (range185 z hz) (range315 z hz)

theorem range3096 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3096 (u3096 z) :=
  Exact.Interval.add (Block024.row_sound (24 : Fin 128)) (range124 z hz) (range313 z hz)

theorem range3097 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3097 (u3097 z) :=
  Exact.Interval.add (Block024.row_sound (25 : Fin 128)) (range141 z hz) (range315 z hz)

theorem range3098 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3098 (u3098 z) :=
  Exact.Interval.mul (Block024.row_sound (26 : Fin 128)) (range2990 z hz) (range3097 z hz)

theorem range3099 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3099 (u3099 z) :=
  Exact.Interval.mul (Block024.row_sound (27 : Fin 128)) (range3095 z hz) (range3096 z hz)

theorem range3100 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3100 (u3100 z) :=
  Exact.Interval.neg (Block024.row_sound (28 : Fin 128)) (range3099 z hz)

theorem range3101 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3101 (u3101 z) :=
  Exact.Interval.add (Block024.row_sound (29 : Fin 128)) (range3098 z hz) (range3100 z hz)

theorem range3102 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3102 (u3102 z) :=
  Exact.Interval.mul (Block024.row_sound (30 : Fin 128)) (range317 z hz) (range3095 z hz)

theorem range3103 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3103 (u3103 z) :=
  Exact.Interval.mul (Block024.row_sound (31 : Fin 128)) (range318 z hz) (range2990 z hz)

theorem range3104 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3104 (u3104 z) :=
  Exact.Interval.neg (Block024.row_sound (32 : Fin 128)) (range3103 z hz)

theorem range3105 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3105 (u3105 z) :=
  Exact.Interval.add (Block024.row_sound (33 : Fin 128)) (range3102 z hz) (range3104 z hz)

theorem range3106 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3106 (u3106 z) :=
  Exact.Interval.add (Block024.row_sound (34 : Fin 128)) (range128 z hz) (range2991 z hz)

theorem range3107 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3107 (u3107 z) :=
  Exact.Interval.add (Block024.row_sound (35 : Fin 128)) (range198 z hz) (range2991 z hz)

theorem range3108 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3108 (u3108 z) :=
  Exact.Interval.mul (Block024.row_sound (36 : Fin 128)) (range3096 z hz) (range3107 z hz)

theorem range3109 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3109 (u3109 z) :=
  Exact.Interval.mul (Block024.row_sound (37 : Fin 128)) (range3106 z hz) (range2990 z hz)

theorem range3110 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3110 (u3110 z) :=
  Exact.Interval.neg (Block024.row_sound (38 : Fin 128)) (range3109 z hz)

theorem range3111 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3111 (u3111 z) :=
  Exact.Interval.add (Block024.row_sound (39 : Fin 128)) (range3108 z hz) (range3110 z hz)

theorem range3112 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3112 (u3112 z) :=
  Exact.Interval.mul (Block024.row_sound (40 : Fin 128)) (range2990 z hz) (range3013 z hz)

theorem range3113 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3113 (u3113 z) :=
  Exact.Interval.mul (Block024.row_sound (41 : Fin 128)) (range3107 z hz) (range317 z hz)

theorem range3114 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3114 (u3114 z) :=
  Exact.Interval.neg (Block024.row_sound (42 : Fin 128)) (range3113 z hz)

theorem range3115 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3115 (u3115 z) :=
  Exact.Interval.add (Block024.row_sound (43 : Fin 128)) (range3112 z hz) (range3114 z hz)

theorem range3116 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3116 (u3116 z) :=
  Exact.Interval.mul (Block024.row_sound (44 : Fin 128)) (range406 z hz) (range2862 z hz)

theorem range3117 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3117 (u3117 z) :=
  Exact.Interval.mul (Block024.row_sound (45 : Fin 128)) (range407 z hz) (range2861 z hz)

theorem range3118 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3118 (u3118 z) :=
  Exact.Interval.neg (Block024.row_sound (46 : Fin 128)) (range3117 z hz)

theorem range3119 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3119 (u3119 z) :=
  Exact.Interval.add (Block024.row_sound (47 : Fin 128)) (range3116 z hz) (range3118 z hz)

theorem range3120 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3120 (u3120 z) :=
  Exact.Interval.add (Block024.row_sound (48 : Fin 128)) (range110 z hz) (range2798 z hz)

theorem range3121 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3121 (u3121 z) :=
  Exact.Interval.mul (Block024.row_sound (49 : Fin 128)) (range2301 z hz) (range2806 z hz)

theorem range3122 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3122 (u3122 z) :=
  Exact.Interval.mul (Block024.row_sound (50 : Fin 128)) (range3120 z hz) (range617 z hz)

theorem range3123 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3123 (u3123 z) :=
  Exact.Interval.neg (Block024.row_sound (51 : Fin 128)) (range3122 z hz)

theorem range3124 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3124 (u3124 z) :=
  Exact.Interval.add (Block024.row_sound (52 : Fin 128)) (range3121 z hz) (range3123 z hz)

theorem range3125 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3125 (u3125 z) :=
  Exact.Interval.mul (Block024.row_sound (53 : Fin 128)) (range454 z hz) (range2742 z hz)

theorem range3126 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3126 (u3126 z) :=
  Exact.Interval.mul (Block024.row_sound (54 : Fin 128)) (range455 z hz) (range2741 z hz)

theorem range3127 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3127 (u3127 z) :=
  Exact.Interval.neg (Block024.row_sound (55 : Fin 128)) (range3126 z hz)

theorem range3128 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3128 (u3128 z) :=
  Exact.Interval.add (Block024.row_sound (56 : Fin 128)) (range3125 z hz) (range3127 z hz)

theorem range3129 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3129 (u3129 z) :=
  Exact.Interval.add (Block024.row_sound (57 : Fin 128)) (range136 z hz) (range2690 z hz)

theorem range3130 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3130 (u3130 z) :=
  Exact.Interval.add (Block024.row_sound (58 : Fin 128)) (range200 z hz) (range2690 z hz)

theorem range3131 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3131 (u3131 z) :=
  Exact.Interval.mul (Block024.row_sound (59 : Fin 128)) (range2449 z hz) (range3130 z hz)

theorem range3132 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3132 (u3132 z) :=
  Exact.Interval.mul (Block024.row_sound (60 : Fin 128)) (range3129 z hz) (range2447 z hz)

theorem range3133 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3133 (u3133 z) :=
  Exact.Interval.neg (Block024.row_sound (61 : Fin 128)) (range3132 z hz)

theorem range3134 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3134 (u3134 z) :=
  Exact.Interval.add (Block024.row_sound (62 : Fin 128)) (range3131 z hz) (range3133 z hz)

theorem range3135 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3135 (u3135 z) :=
  Exact.Interval.mul (Block024.row_sound (63 : Fin 128)) (range2447 z hz) (range2698 z hz)

theorem range3136 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3136 (u3136 z) :=
  Exact.Interval.mul (Block024.row_sound (64 : Fin 128)) (range3130 z hz) (range2697 z hz)

theorem range3137 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3137 (u3137 z) :=
  Exact.Interval.neg (Block024.row_sound (65 : Fin 128)) (range3136 z hz)

theorem range3138 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3138 (u3138 z) :=
  Exact.Interval.add (Block024.row_sound (66 : Fin 128)) (range3135 z hz) (range3137 z hz)

theorem range3139 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3139 (u3139 z) :=
  Exact.Interval.mul (Block024.row_sound (67 : Fin 128)) (range538 z hz) (range2560 z hz)

theorem range3140 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3140 (u3140 z) :=
  Exact.Interval.mul (Block024.row_sound (68 : Fin 128)) (range539 z hz) (range538 z hz)

theorem range3141 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3141 (u3141 z) :=
  Exact.Interval.neg (Block024.row_sound (69 : Fin 128)) (range3140 z hz)

theorem range3142 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3142 (u3142 z) :=
  Exact.Interval.add (Block024.row_sound (70 : Fin 128)) (range3139 z hz) (range3141 z hz)

theorem range3143 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3143 (u3143 z) :=
  Exact.Interval.add (Block024.row_sound (71 : Fin 128)) (range114 z hz) (range2499 z hz)

theorem range3144 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3144 (u3144 z) :=
  Exact.Interval.mul (Block024.row_sound (72 : Fin 128)) (range2604 z hz) (range2506 z hz)

theorem range3145 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3145 (u3145 z) :=
  Exact.Interval.mul (Block024.row_sound (73 : Fin 128)) (range3143 z hz) (range504 z hz)

theorem range3146 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3146 (u3146 z) :=
  Exact.Interval.neg (Block024.row_sound (74 : Fin 128)) (range3145 z hz)

theorem range3147 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3147 (u3147 z) :=
  Exact.Interval.add (Block024.row_sound (75 : Fin 128)) (range3144 z hz) (range3146 z hz)

theorem range3148 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3148 (u3148 z) :=
  Exact.Interval.mul (Block024.row_sound (76 : Fin 128)) (range580 z hz) (range2448 z hz)

theorem range3149 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3149 (u3149 z) :=
  Exact.Interval.mul (Block024.row_sound (77 : Fin 128)) (range581 z hz) (range2447 z hz)

theorem range3150 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3150 (u3150 z) :=
  Exact.Interval.neg (Block024.row_sound (78 : Fin 128)) (range3149 z hz)

theorem range3151 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3151 (u3151 z) :=
  Exact.Interval.add (Block024.row_sound (79 : Fin 128)) (range3148 z hz) (range3150 z hz)

theorem range3152 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3152 (u3152 z) :=
  Exact.Interval.add (Block024.row_sound (80 : Fin 128)) (range139 z hz) (range2392 z hz)

theorem range3153 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3153 (u3153 z) :=
  Exact.Interval.add (Block024.row_sound (81 : Fin 128)) (range201 z hz) (range2392 z hz)

theorem range3154 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3154 (u3154 z) :=
  Exact.Interval.mul (Block024.row_sound (82 : Fin 128)) (range2743 z hz) (range3153 z hz)

theorem range3155 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3155 (u3155 z) :=
  Exact.Interval.mul (Block024.row_sound (83 : Fin 128)) (range3152 z hz) (range2741 z hz)

theorem range3156 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3156 (u3156 z) :=
  Exact.Interval.neg (Block024.row_sound (84 : Fin 128)) (range3155 z hz)

theorem range3157 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3157 (u3157 z) :=
  Exact.Interval.add (Block024.row_sound (85 : Fin 128)) (range3154 z hz) (range3156 z hz)

theorem range3158 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3158 (u3158 z) :=
  Exact.Interval.mul (Block024.row_sound (86 : Fin 128)) (range2741 z hz) (range2400 z hz)

theorem range3159 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3159 (u3159 z) :=
  Exact.Interval.mul (Block024.row_sound (87 : Fin 128)) (range3153 z hz) (range2399 z hz)

theorem range3160 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3160 (u3160 z) :=
  Exact.Interval.neg (Block024.row_sound (88 : Fin 128)) (range3159 z hz)

theorem range3161 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3161 (u3161 z) :=
  Exact.Interval.add (Block024.row_sound (89 : Fin 128)) (range3158 z hz) (range3160 z hz)

theorem range3162 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3162 (u3162 z) :=
  Exact.Interval.mul (Block024.row_sound (90 : Fin 128)) (range651 z hz) (range2255 z hz)

theorem range3163 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3163 (u3163 z) :=
  Exact.Interval.mul (Block024.row_sound (91 : Fin 128)) (range652 z hz) (range2254 z hz)

theorem range3164 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3164 (u3164 z) :=
  Exact.Interval.neg (Block024.row_sound (92 : Fin 128)) (range3163 z hz)

theorem range3165 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3165 (u3165 z) :=
  Exact.Interval.add (Block024.row_sound (93 : Fin 128)) (range3162 z hz) (range3164 z hz)

theorem range3166 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3166 (u3166 z) :=
  Exact.Interval.mul (Block024.row_sound (94 : Fin 128)) (range730 z hz) (range687 z hz)

theorem range3167 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3167 (u3167 z) :=
  Exact.Interval.mul (Block024.row_sound (95 : Fin 128)) (range731 z hz) (range685 z hz)

theorem range3168 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3168 (u3168 z) :=
  Exact.Interval.neg (Block024.row_sound (96 : Fin 128)) (range3167 z hz)

theorem range3169 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3169 (u3169 z) :=
  Exact.Interval.add (Block024.row_sound (97 : Fin 128)) (range3166 z hz) (range3168 z hz)

theorem range3170 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3170 (u3170 z) :=
  Exact.Interval.mul (Block024.row_sound (98 : Fin 128)) (range688 z hz) (range769 z hz)

theorem range3171 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3171 (u3171 z) :=
  Exact.Interval.mul (Block024.row_sound (99 : Fin 128)) (range689 z hz) (range768 z hz)

theorem range3172 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3172 (u3172 z) :=
  Exact.Interval.neg (Block024.row_sound (100 : Fin 128)) (range3171 z hz)

theorem range3173 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3173 (u3173 z) :=
  Exact.Interval.add (Block024.row_sound (101 : Fin 128)) (range3170 z hz) (range3172 z hz)

theorem range3174 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3174 (u3174 z) :=
  Exact.Interval.mul (Block024.row_sound (102 : Fin 128)) (range770 z hz) (range729 z hz)

theorem range3175 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3175 (u3175 z) :=
  Exact.Interval.mul (Block024.row_sound (103 : Fin 128)) (range771 z hz) (range728 z hz)

theorem range3176 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3176 (u3176 z) :=
  Exact.Interval.neg (Block024.row_sound (104 : Fin 128)) (range3175 z hz)

theorem range3177 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3177 (u3177 z) :=
  Exact.Interval.add (Block024.row_sound (105 : Fin 128)) (range3174 z hz) (range3176 z hz)

theorem range3178 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3178 (u3178 z) :=
  Exact.Interval.mul (Block024.row_sound (106 : Fin 128)) (range848 z hz) (range2080 z hz)

theorem range3179 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3179 (u3179 z) :=
  Exact.Interval.mul (Block024.row_sound (107 : Fin 128)) (range849 z hz) (range2079 z hz)

theorem range3180 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3180 (u3180 z) :=
  Exact.Interval.neg (Block024.row_sound (108 : Fin 128)) (range3179 z hz)

theorem range3181 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3181 (u3181 z) :=
  Exact.Interval.add (Block024.row_sound (109 : Fin 128)) (range3178 z hz) (range3180 z hz)

theorem range3182 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3182 (u3182 z) :=
  Exact.Interval.mul (Block024.row_sound (110 : Fin 128)) (range808 z hz) (range847 z hz)

theorem range3183 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3183 (u3183 z) :=
  Exact.Interval.mul (Block024.row_sound (111 : Fin 128)) (range809 z hz) (range846 z hz)

theorem range3184 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3184 (u3184 z) :=
  Exact.Interval.neg (Block024.row_sound (112 : Fin 128)) (range3183 z hz)

theorem range3185 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3185 (u3185 z) :=
  Exact.Interval.add (Block024.row_sound (113 : Fin 128)) (range3182 z hz) (range3184 z hz)

theorem range3186 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3186 (u3186 z) :=
  Exact.Interval.mul (Block024.row_sound (114 : Fin 128)) (range882 z hz) (range915 z hz)

theorem range3187 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3187 (u3187 z) :=
  Exact.Interval.mul (Block024.row_sound (115 : Fin 128)) (range883 z hz) (range882 z hz)

theorem range3188 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3188 (u3188 z) :=
  Exact.Interval.neg (Block024.row_sound (116 : Fin 128)) (range3187 z hz)

theorem range3189 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3189 (u3189 z) :=
  Exact.Interval.add (Block024.row_sound (117 : Fin 128)) (range3186 z hz) (range3188 z hz)

theorem range3190 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3190 (u3190 z) :=
  Exact.Interval.add (Block024.row_sound (118 : Fin 128)) (range235 z hz) (range313 z hz)

theorem range3191 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3191 (u3191 z) :=
  Exact.Interval.add (Block024.row_sound (119 : Fin 128)) (range238 z hz) (range315 z hz)

theorem range3192 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3192 (u3192 z) :=
  Exact.Interval.mul (Block024.row_sound (120 : Fin 128)) (range3190 z hz) (range316 z hz)

theorem range3193 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3193 (u3193 z) :=
  Exact.Interval.mul (Block024.row_sound (121 : Fin 128)) (range3191 z hz) (range314 z hz)

theorem range3194 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3194 (u3194 z) :=
  Exact.Interval.neg (Block024.row_sound (122 : Fin 128)) (range3193 z hz)

theorem range3195 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3195 (u3195 z) :=
  Exact.Interval.add (Block024.row_sound (123 : Fin 128)) (range3192 z hz) (range3194 z hz)

theorem range3196 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3196 (u3196 z) :=
  Exact.Interval.add (Block024.row_sound (124 : Fin 128)) (range242 z hz) (range313 z hz)

theorem range3197 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3197 (u3197 z) :=
  Exact.Interval.add (Block024.row_sound (125 : Fin 128)) (range294 z hz) (range315 z hz)

theorem range3198 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3198 (u3198 z) :=
  Exact.Interval.mul (Block024.row_sound (126 : Fin 128)) (range3196 z hz) (range3191 z hz)

theorem range3199 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3199 (u3199 z) :=
  Exact.Interval.mul (Block024.row_sound (127 : Fin 128)) (range3197 z hz) (range3190 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b2301 b238 b2392 b2449 b246 b2499 b250 b254 b258 b2604 b262 b266 b2690 b270 b273 b2743 b276 b278 b2798 b280 b282 b284 b285 b286 b287 b288 b289 b290 b2991 b3006 b3096 b3106 b3120 b3129 b3143 b3152 b3190 b3196 b3198 b3199 b3200 b3201 b3202 b3203 b3204 b3205 b3206 b3207 b3208 b3209 b3210 b3211 b3212 b3213 b3214 b3215 b3216 b3217 b3218 b3219 b3220 b3221 b3222 b3223 b3224 b3225 b3226 b3227 b3228 b3229 b3230 b3231 b3232 b3233 b3234 b3235 b3236 b3237 b3238 b3239 b3240 b3241 b3242 b3243 b3244 b3245 b3246 b3247 b3248 b3249 b3250 b3251 b3252 b3253 b3254 b3255 b3256 b3257 b3258 b3259 b3260 b3261 b3262 b3263 b3264 b3265 b3266 b3267 b3268 b3269 b3270 b3271 b3272 b3273 b3274 b3275 b3276 b3277 b3278 b3279 b3280 b3281 b3282 b3283 b3284 b3285 b3286 b3287 b3288 b3289 b3290 b3291 b3292 b3293 b3294 b3295 b3296 b3297 b3298 b3299 b3300 b3301 b3302 b3303 b3304 b3305 b3306 b3307 b3308 b3309 b3310 b3311 b3312 b3313 b3314 b3315 b3316 b3317 b3318 b3319 b3320 b3321 b3322 b3323 b3324 b3325 b3326 b3327 b368 b369 b370 b371 b402 b403 b404 b405 b450 b451 b452 b453 b500 b501 b502 b503 b534 b535 b536 b537 b576 b577 b578 b579 b613 b615 b616)
open DiskCovering.N27.Upper.Circuit (u3200 u3201 u3202 u3203 u3204 u3205 u3206 u3207 u3208 u3209 u3210 u3211 u3212 u3213 u3214 u3215 u3216 u3217 u3218 u3219 u3220 u3221 u3222 u3223 u3224 u3225 u3226 u3227 u3228 u3229 u3230 u3231 u3232 u3233 u3234 u3235 u3236 u3237 u3238 u3239 u3240 u3241 u3242 u3243 u3244 u3245 u3246 u3247 u3248 u3249 u3250 u3251 u3252 u3253 u3254 u3255 u3256 u3257 u3258 u3259 u3260 u3261 u3262 u3263 u3264 u3265 u3266 u3267 u3268 u3269 u3270 u3271 u3272 u3273 u3274 u3275 u3276 u3277 u3278 u3279 u3280 u3281 u3282 u3283 u3284 u3285 u3286 u3287 u3288 u3289 u3290 u3291 u3292 u3293 u3294 u3295 u3296 u3297 u3298 u3299 u3300 u3301 u3302 u3303 u3304 u3305 u3306 u3307 u3308 u3309 u3310 u3311 u3312 u3313 u3314 u3315 u3316 u3317 u3318 u3319 u3320 u3321 u3322 u3323 u3324 u3325 u3326 u3327)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block025

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .neg b3199 b3200,
  .add b3198 b3200 b3201,
  .add b246 b2991 b3202,
  .mul b3196 b3106 b3203,
  .mul b3202 b3096 b3204,
  .neg b3204 b3205,
  .add b3203 b3205 b3206,
  .add b238 b2991 b3207,
  .mul b3190 b3202 b3208,
  .mul b3207 b3196 b3209,
  .neg b3209 b3210,
  .add b3208 b3210 b3211,
  .add b250 b368 b3212,
  .add b254 b370 b3213,
  .mul b3212 b371 b3214,
  .mul b3213 b369 b3215,
  .neg b3215 b3216,
  .add b3214 b3216 b3217,
  .add b246 b370 b3218,
  .mul b3006 b3213 b3219,
  .mul b3218 b3212 b3220,
  .neg b3220 b3221,
  .add b3219 b3221 b3222,
  .add b258 b402 b3223,
  .add b262 b404 b3224,
  .mul b3223 b405 b3225,
  .mul b3224 b403 b3226,
  .neg b3226 b3227,
  .add b3225 b3227 b3228,
  .add b250 b402 b3229,
  .add b254 b404 b3230,
  .mul b3229 b3224 b3231,
  .mul b3230 b3223 b3232,
  .neg b3232 b3233,
  .add b3231 b3233 b3234,
  .add b266 b613 b3235,
  .add b270 b2798 b3236,
  .mul b3235 b3120 b3237,
  .mul b3236 b2301 b3238,
  .neg b3238 b3239,
  .add b3237 b3239 b3240,
  .add b258 b613 b3241,
  .add b262 b2798 b3242,
  .mul b3241 b3236 b3243,
  .mul b3242 b3235 b3244,
  .neg b3244 b3245,
  .add b3243 b3245 b3246,
  .add b273 b450 b3247,
  .add b276 b452 b3248,
  .mul b3247 b453 b3249,
  .mul b3248 b451 b3250,
  .neg b3250 b3251,
  .add b3249 b3251 b3252,
  .add b266 b450 b3253,
  .add b270 b452 b3254,
  .mul b3253 b3248 b3255,
  .mul b3254 b3247 b3256,
  .neg b3256 b3257,
  .add b3255 b3257 b3258,
  .add b278 b576 b3259,
  .add b280 b2690 b3260,
  .mul b3259 b3129 b3261,
  .mul b3260 b2449 b3262,
  .neg b3262 b3263,
  .add b3261 b3263 b3264,
  .add b273 b576 b3265,
  .add b276 b2690 b3266,
  .mul b3265 b3260 b3267,
  .mul b3266 b3259 b3268,
  .neg b3268 b3269,
  .add b3267 b3269 b3270,
  .add b282 b500 b3271,
  .add b284 b502 b3272,
  .mul b3271 b503 b3273,
  .mul b3272 b501 b3274,
  .neg b3274 b3275,
  .add b3273 b3275 b3276,
  .add b278 b500 b3277,
  .add b280 b502 b3278,
  .mul b3277 b3272 b3279,
  .mul b3278 b3271 b3280,
  .neg b3280 b3281,
  .add b3279 b3281 b3282,
  .add b282 b534 b3283,
  .add b285 b536 b3284,
  .mul b3283 b537 b3285,
  .mul b3284 b535 b3286,
  .neg b3286 b3287,
  .add b3285 b3287 b3288,
  .add b284 b536 b3289,
  .mul b3283 b3284 b3290,
  .mul b3289 b3283 b3291,
  .neg b3291 b3292,
  .add b3290 b3292 b3293,
  .add b286 b2499 b3294,
  .mul b3277 b3143 b3295,
  .mul b3294 b2604 b3296,
  .neg b3296 b3297,
  .add b3295 b3297 b3298,
  .add b285 b2499 b3299,
  .mul b3271 b3294 b3300,
  .mul b3299 b3277 b3301,
  .neg b3301 b3302,
  .add b3300 b3302 b3303,
  .add b287 b576 b3304,
  .add b288 b578 b3305,
  .mul b3304 b579 b3306,
  .mul b3305 b577 b3307,
  .neg b3307 b3308,
  .add b3306 b3308 b3309,
  .add b286 b578 b3310,
  .mul b3259 b3305 b3311,
  .mul b3310 b3304 b3312,
  .neg b3312 b3313,
  .add b3311 b3313 b3314,
  .add b289 b2392 b3315,
  .mul b3253 b3152 b3316,
  .mul b3315 b2743 b3317,
  .neg b3317 b3318,
  .add b3316 b3318 b3319,
  .add b287 b450 b3320,
  .add b288 b2392 b3321,
  .mul b3320 b3315 b3322,
  .mul b3321 b3253 b3323,
  .neg b3323 b3324,
  .add b3322 b3324 b3325,
  .add b290 b615 b3326,
  .mul b3241 b616 b3327]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block025

theorem range3200 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3200 (u3200 z) :=
  Exact.Interval.neg (Block025.row_sound (0 : Fin 128)) (range3199 z hz)

theorem range3201 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3201 (u3201 z) :=
  Exact.Interval.add (Block025.row_sound (1 : Fin 128)) (range3198 z hz) (range3200 z hz)

theorem range3202 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3202 (u3202 z) :=
  Exact.Interval.add (Block025.row_sound (2 : Fin 128)) (range246 z hz) (range2991 z hz)

theorem range3203 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3203 (u3203 z) :=
  Exact.Interval.mul (Block025.row_sound (3 : Fin 128)) (range3196 z hz) (range3106 z hz)

theorem range3204 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3204 (u3204 z) :=
  Exact.Interval.mul (Block025.row_sound (4 : Fin 128)) (range3202 z hz) (range3096 z hz)

theorem range3205 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3205 (u3205 z) :=
  Exact.Interval.neg (Block025.row_sound (5 : Fin 128)) (range3204 z hz)

theorem range3206 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3206 (u3206 z) :=
  Exact.Interval.add (Block025.row_sound (6 : Fin 128)) (range3203 z hz) (range3205 z hz)

theorem range3207 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3207 (u3207 z) :=
  Exact.Interval.add (Block025.row_sound (7 : Fin 128)) (range238 z hz) (range2991 z hz)

theorem range3208 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3208 (u3208 z) :=
  Exact.Interval.mul (Block025.row_sound (8 : Fin 128)) (range3190 z hz) (range3202 z hz)

theorem range3209 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3209 (u3209 z) :=
  Exact.Interval.mul (Block025.row_sound (9 : Fin 128)) (range3207 z hz) (range3196 z hz)

theorem range3210 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3210 (u3210 z) :=
  Exact.Interval.neg (Block025.row_sound (10 : Fin 128)) (range3209 z hz)

theorem range3211 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3211 (u3211 z) :=
  Exact.Interval.add (Block025.row_sound (11 : Fin 128)) (range3208 z hz) (range3210 z hz)

theorem range3212 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3212 (u3212 z) :=
  Exact.Interval.add (Block025.row_sound (12 : Fin 128)) (range250 z hz) (range368 z hz)

theorem range3213 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3213 (u3213 z) :=
  Exact.Interval.add (Block025.row_sound (13 : Fin 128)) (range254 z hz) (range370 z hz)

theorem range3214 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3214 (u3214 z) :=
  Exact.Interval.mul (Block025.row_sound (14 : Fin 128)) (range3212 z hz) (range371 z hz)

theorem range3215 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3215 (u3215 z) :=
  Exact.Interval.mul (Block025.row_sound (15 : Fin 128)) (range3213 z hz) (range369 z hz)

theorem range3216 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3216 (u3216 z) :=
  Exact.Interval.neg (Block025.row_sound (16 : Fin 128)) (range3215 z hz)

theorem range3217 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3217 (u3217 z) :=
  Exact.Interval.add (Block025.row_sound (17 : Fin 128)) (range3214 z hz) (range3216 z hz)

theorem range3218 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3218 (u3218 z) :=
  Exact.Interval.add (Block025.row_sound (18 : Fin 128)) (range246 z hz) (range370 z hz)

theorem range3219 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3219 (u3219 z) :=
  Exact.Interval.mul (Block025.row_sound (19 : Fin 128)) (range3006 z hz) (range3213 z hz)

theorem range3220 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3220 (u3220 z) :=
  Exact.Interval.mul (Block025.row_sound (20 : Fin 128)) (range3218 z hz) (range3212 z hz)

theorem range3221 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3221 (u3221 z) :=
  Exact.Interval.neg (Block025.row_sound (21 : Fin 128)) (range3220 z hz)

theorem range3222 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3222 (u3222 z) :=
  Exact.Interval.add (Block025.row_sound (22 : Fin 128)) (range3219 z hz) (range3221 z hz)

theorem range3223 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3223 (u3223 z) :=
  Exact.Interval.add (Block025.row_sound (23 : Fin 128)) (range258 z hz) (range402 z hz)

theorem range3224 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3224 (u3224 z) :=
  Exact.Interval.add (Block025.row_sound (24 : Fin 128)) (range262 z hz) (range404 z hz)

theorem range3225 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3225 (u3225 z) :=
  Exact.Interval.mul (Block025.row_sound (25 : Fin 128)) (range3223 z hz) (range405 z hz)

theorem range3226 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3226 (u3226 z) :=
  Exact.Interval.mul (Block025.row_sound (26 : Fin 128)) (range3224 z hz) (range403 z hz)

theorem range3227 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3227 (u3227 z) :=
  Exact.Interval.neg (Block025.row_sound (27 : Fin 128)) (range3226 z hz)

theorem range3228 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3228 (u3228 z) :=
  Exact.Interval.add (Block025.row_sound (28 : Fin 128)) (range3225 z hz) (range3227 z hz)

theorem range3229 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3229 (u3229 z) :=
  Exact.Interval.add (Block025.row_sound (29 : Fin 128)) (range250 z hz) (range402 z hz)

theorem range3230 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3230 (u3230 z) :=
  Exact.Interval.add (Block025.row_sound (30 : Fin 128)) (range254 z hz) (range404 z hz)

theorem range3231 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3231 (u3231 z) :=
  Exact.Interval.mul (Block025.row_sound (31 : Fin 128)) (range3229 z hz) (range3224 z hz)

theorem range3232 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3232 (u3232 z) :=
  Exact.Interval.mul (Block025.row_sound (32 : Fin 128)) (range3230 z hz) (range3223 z hz)

theorem range3233 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3233 (u3233 z) :=
  Exact.Interval.neg (Block025.row_sound (33 : Fin 128)) (range3232 z hz)

theorem range3234 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3234 (u3234 z) :=
  Exact.Interval.add (Block025.row_sound (34 : Fin 128)) (range3231 z hz) (range3233 z hz)

theorem range3235 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3235 (u3235 z) :=
  Exact.Interval.add (Block025.row_sound (35 : Fin 128)) (range266 z hz) (range613 z hz)

theorem range3236 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3236 (u3236 z) :=
  Exact.Interval.add (Block025.row_sound (36 : Fin 128)) (range270 z hz) (range2798 z hz)

theorem range3237 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3237 (u3237 z) :=
  Exact.Interval.mul (Block025.row_sound (37 : Fin 128)) (range3235 z hz) (range3120 z hz)

theorem range3238 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3238 (u3238 z) :=
  Exact.Interval.mul (Block025.row_sound (38 : Fin 128)) (range3236 z hz) (range2301 z hz)

theorem range3239 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3239 (u3239 z) :=
  Exact.Interval.neg (Block025.row_sound (39 : Fin 128)) (range3238 z hz)

theorem range3240 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3240 (u3240 z) :=
  Exact.Interval.add (Block025.row_sound (40 : Fin 128)) (range3237 z hz) (range3239 z hz)

theorem range3241 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3241 (u3241 z) :=
  Exact.Interval.add (Block025.row_sound (41 : Fin 128)) (range258 z hz) (range613 z hz)

theorem range3242 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3242 (u3242 z) :=
  Exact.Interval.add (Block025.row_sound (42 : Fin 128)) (range262 z hz) (range2798 z hz)

theorem range3243 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3243 (u3243 z) :=
  Exact.Interval.mul (Block025.row_sound (43 : Fin 128)) (range3241 z hz) (range3236 z hz)

theorem range3244 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3244 (u3244 z) :=
  Exact.Interval.mul (Block025.row_sound (44 : Fin 128)) (range3242 z hz) (range3235 z hz)

theorem range3245 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3245 (u3245 z) :=
  Exact.Interval.neg (Block025.row_sound (45 : Fin 128)) (range3244 z hz)

theorem range3246 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3246 (u3246 z) :=
  Exact.Interval.add (Block025.row_sound (46 : Fin 128)) (range3243 z hz) (range3245 z hz)

theorem range3247 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3247 (u3247 z) :=
  Exact.Interval.add (Block025.row_sound (47 : Fin 128)) (range273 z hz) (range450 z hz)

theorem range3248 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3248 (u3248 z) :=
  Exact.Interval.add (Block025.row_sound (48 : Fin 128)) (range276 z hz) (range452 z hz)

theorem range3249 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3249 (u3249 z) :=
  Exact.Interval.mul (Block025.row_sound (49 : Fin 128)) (range3247 z hz) (range453 z hz)

theorem range3250 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3250 (u3250 z) :=
  Exact.Interval.mul (Block025.row_sound (50 : Fin 128)) (range3248 z hz) (range451 z hz)

theorem range3251 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3251 (u3251 z) :=
  Exact.Interval.neg (Block025.row_sound (51 : Fin 128)) (range3250 z hz)

theorem range3252 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3252 (u3252 z) :=
  Exact.Interval.add (Block025.row_sound (52 : Fin 128)) (range3249 z hz) (range3251 z hz)

theorem range3253 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3253 (u3253 z) :=
  Exact.Interval.add (Block025.row_sound (53 : Fin 128)) (range266 z hz) (range450 z hz)

theorem range3254 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3254 (u3254 z) :=
  Exact.Interval.add (Block025.row_sound (54 : Fin 128)) (range270 z hz) (range452 z hz)

theorem range3255 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3255 (u3255 z) :=
  Exact.Interval.mul (Block025.row_sound (55 : Fin 128)) (range3253 z hz) (range3248 z hz)

theorem range3256 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3256 (u3256 z) :=
  Exact.Interval.mul (Block025.row_sound (56 : Fin 128)) (range3254 z hz) (range3247 z hz)

theorem range3257 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3257 (u3257 z) :=
  Exact.Interval.neg (Block025.row_sound (57 : Fin 128)) (range3256 z hz)

theorem range3258 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3258 (u3258 z) :=
  Exact.Interval.add (Block025.row_sound (58 : Fin 128)) (range3255 z hz) (range3257 z hz)

theorem range3259 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3259 (u3259 z) :=
  Exact.Interval.add (Block025.row_sound (59 : Fin 128)) (range278 z hz) (range576 z hz)

theorem range3260 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3260 (u3260 z) :=
  Exact.Interval.add (Block025.row_sound (60 : Fin 128)) (range280 z hz) (range2690 z hz)

theorem range3261 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3261 (u3261 z) :=
  Exact.Interval.mul (Block025.row_sound (61 : Fin 128)) (range3259 z hz) (range3129 z hz)

theorem range3262 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3262 (u3262 z) :=
  Exact.Interval.mul (Block025.row_sound (62 : Fin 128)) (range3260 z hz) (range2449 z hz)

theorem range3263 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3263 (u3263 z) :=
  Exact.Interval.neg (Block025.row_sound (63 : Fin 128)) (range3262 z hz)

theorem range3264 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3264 (u3264 z) :=
  Exact.Interval.add (Block025.row_sound (64 : Fin 128)) (range3261 z hz) (range3263 z hz)

theorem range3265 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3265 (u3265 z) :=
  Exact.Interval.add (Block025.row_sound (65 : Fin 128)) (range273 z hz) (range576 z hz)

theorem range3266 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3266 (u3266 z) :=
  Exact.Interval.add (Block025.row_sound (66 : Fin 128)) (range276 z hz) (range2690 z hz)

theorem range3267 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3267 (u3267 z) :=
  Exact.Interval.mul (Block025.row_sound (67 : Fin 128)) (range3265 z hz) (range3260 z hz)

theorem range3268 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3268 (u3268 z) :=
  Exact.Interval.mul (Block025.row_sound (68 : Fin 128)) (range3266 z hz) (range3259 z hz)

theorem range3269 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3269 (u3269 z) :=
  Exact.Interval.neg (Block025.row_sound (69 : Fin 128)) (range3268 z hz)

theorem range3270 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3270 (u3270 z) :=
  Exact.Interval.add (Block025.row_sound (70 : Fin 128)) (range3267 z hz) (range3269 z hz)

theorem range3271 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3271 (u3271 z) :=
  Exact.Interval.add (Block025.row_sound (71 : Fin 128)) (range282 z hz) (range500 z hz)

theorem range3272 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3272 (u3272 z) :=
  Exact.Interval.add (Block025.row_sound (72 : Fin 128)) (range284 z hz) (range502 z hz)

theorem range3273 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3273 (u3273 z) :=
  Exact.Interval.mul (Block025.row_sound (73 : Fin 128)) (range3271 z hz) (range503 z hz)

theorem range3274 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3274 (u3274 z) :=
  Exact.Interval.mul (Block025.row_sound (74 : Fin 128)) (range3272 z hz) (range501 z hz)

theorem range3275 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3275 (u3275 z) :=
  Exact.Interval.neg (Block025.row_sound (75 : Fin 128)) (range3274 z hz)

theorem range3276 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3276 (u3276 z) :=
  Exact.Interval.add (Block025.row_sound (76 : Fin 128)) (range3273 z hz) (range3275 z hz)

theorem range3277 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3277 (u3277 z) :=
  Exact.Interval.add (Block025.row_sound (77 : Fin 128)) (range278 z hz) (range500 z hz)

theorem range3278 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3278 (u3278 z) :=
  Exact.Interval.add (Block025.row_sound (78 : Fin 128)) (range280 z hz) (range502 z hz)

theorem range3279 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3279 (u3279 z) :=
  Exact.Interval.mul (Block025.row_sound (79 : Fin 128)) (range3277 z hz) (range3272 z hz)

theorem range3280 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3280 (u3280 z) :=
  Exact.Interval.mul (Block025.row_sound (80 : Fin 128)) (range3278 z hz) (range3271 z hz)

theorem range3281 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3281 (u3281 z) :=
  Exact.Interval.neg (Block025.row_sound (81 : Fin 128)) (range3280 z hz)

theorem range3282 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3282 (u3282 z) :=
  Exact.Interval.add (Block025.row_sound (82 : Fin 128)) (range3279 z hz) (range3281 z hz)

theorem range3283 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3283 (u3283 z) :=
  Exact.Interval.add (Block025.row_sound (83 : Fin 128)) (range282 z hz) (range534 z hz)

theorem range3284 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3284 (u3284 z) :=
  Exact.Interval.add (Block025.row_sound (84 : Fin 128)) (range285 z hz) (range536 z hz)

theorem range3285 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3285 (u3285 z) :=
  Exact.Interval.mul (Block025.row_sound (85 : Fin 128)) (range3283 z hz) (range537 z hz)

theorem range3286 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3286 (u3286 z) :=
  Exact.Interval.mul (Block025.row_sound (86 : Fin 128)) (range3284 z hz) (range535 z hz)

theorem range3287 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3287 (u3287 z) :=
  Exact.Interval.neg (Block025.row_sound (87 : Fin 128)) (range3286 z hz)

theorem range3288 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3288 (u3288 z) :=
  Exact.Interval.add (Block025.row_sound (88 : Fin 128)) (range3285 z hz) (range3287 z hz)

theorem range3289 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3289 (u3289 z) :=
  Exact.Interval.add (Block025.row_sound (89 : Fin 128)) (range284 z hz) (range536 z hz)

theorem range3290 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3290 (u3290 z) :=
  Exact.Interval.mul (Block025.row_sound (90 : Fin 128)) (range3283 z hz) (range3284 z hz)

theorem range3291 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3291 (u3291 z) :=
  Exact.Interval.mul (Block025.row_sound (91 : Fin 128)) (range3289 z hz) (range3283 z hz)

theorem range3292 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3292 (u3292 z) :=
  Exact.Interval.neg (Block025.row_sound (92 : Fin 128)) (range3291 z hz)

theorem range3293 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3293 (u3293 z) :=
  Exact.Interval.add (Block025.row_sound (93 : Fin 128)) (range3290 z hz) (range3292 z hz)

theorem range3294 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3294 (u3294 z) :=
  Exact.Interval.add (Block025.row_sound (94 : Fin 128)) (range286 z hz) (range2499 z hz)

theorem range3295 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3295 (u3295 z) :=
  Exact.Interval.mul (Block025.row_sound (95 : Fin 128)) (range3277 z hz) (range3143 z hz)

theorem range3296 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3296 (u3296 z) :=
  Exact.Interval.mul (Block025.row_sound (96 : Fin 128)) (range3294 z hz) (range2604 z hz)

theorem range3297 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3297 (u3297 z) :=
  Exact.Interval.neg (Block025.row_sound (97 : Fin 128)) (range3296 z hz)

theorem range3298 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3298 (u3298 z) :=
  Exact.Interval.add (Block025.row_sound (98 : Fin 128)) (range3295 z hz) (range3297 z hz)

theorem range3299 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3299 (u3299 z) :=
  Exact.Interval.add (Block025.row_sound (99 : Fin 128)) (range285 z hz) (range2499 z hz)

theorem range3300 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3300 (u3300 z) :=
  Exact.Interval.mul (Block025.row_sound (100 : Fin 128)) (range3271 z hz) (range3294 z hz)

theorem range3301 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3301 (u3301 z) :=
  Exact.Interval.mul (Block025.row_sound (101 : Fin 128)) (range3299 z hz) (range3277 z hz)

theorem range3302 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3302 (u3302 z) :=
  Exact.Interval.neg (Block025.row_sound (102 : Fin 128)) (range3301 z hz)

theorem range3303 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3303 (u3303 z) :=
  Exact.Interval.add (Block025.row_sound (103 : Fin 128)) (range3300 z hz) (range3302 z hz)

theorem range3304 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3304 (u3304 z) :=
  Exact.Interval.add (Block025.row_sound (104 : Fin 128)) (range287 z hz) (range576 z hz)

theorem range3305 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3305 (u3305 z) :=
  Exact.Interval.add (Block025.row_sound (105 : Fin 128)) (range288 z hz) (range578 z hz)

theorem range3306 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3306 (u3306 z) :=
  Exact.Interval.mul (Block025.row_sound (106 : Fin 128)) (range3304 z hz) (range579 z hz)

theorem range3307 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3307 (u3307 z) :=
  Exact.Interval.mul (Block025.row_sound (107 : Fin 128)) (range3305 z hz) (range577 z hz)

theorem range3308 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3308 (u3308 z) :=
  Exact.Interval.neg (Block025.row_sound (108 : Fin 128)) (range3307 z hz)

theorem range3309 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3309 (u3309 z) :=
  Exact.Interval.add (Block025.row_sound (109 : Fin 128)) (range3306 z hz) (range3308 z hz)

theorem range3310 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3310 (u3310 z) :=
  Exact.Interval.add (Block025.row_sound (110 : Fin 128)) (range286 z hz) (range578 z hz)

theorem range3311 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3311 (u3311 z) :=
  Exact.Interval.mul (Block025.row_sound (111 : Fin 128)) (range3259 z hz) (range3305 z hz)

theorem range3312 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3312 (u3312 z) :=
  Exact.Interval.mul (Block025.row_sound (112 : Fin 128)) (range3310 z hz) (range3304 z hz)

theorem range3313 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3313 (u3313 z) :=
  Exact.Interval.neg (Block025.row_sound (113 : Fin 128)) (range3312 z hz)

theorem range3314 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3314 (u3314 z) :=
  Exact.Interval.add (Block025.row_sound (114 : Fin 128)) (range3311 z hz) (range3313 z hz)

theorem range3315 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3315 (u3315 z) :=
  Exact.Interval.add (Block025.row_sound (115 : Fin 128)) (range289 z hz) (range2392 z hz)

theorem range3316 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3316 (u3316 z) :=
  Exact.Interval.mul (Block025.row_sound (116 : Fin 128)) (range3253 z hz) (range3152 z hz)

theorem range3317 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3317 (u3317 z) :=
  Exact.Interval.mul (Block025.row_sound (117 : Fin 128)) (range3315 z hz) (range2743 z hz)

theorem range3318 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3318 (u3318 z) :=
  Exact.Interval.neg (Block025.row_sound (118 : Fin 128)) (range3317 z hz)

theorem range3319 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3319 (u3319 z) :=
  Exact.Interval.add (Block025.row_sound (119 : Fin 128)) (range3316 z hz) (range3318 z hz)

theorem range3320 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3320 (u3320 z) :=
  Exact.Interval.add (Block025.row_sound (120 : Fin 128)) (range287 z hz) (range450 z hz)

theorem range3321 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3321 (u3321 z) :=
  Exact.Interval.add (Block025.row_sound (121 : Fin 128)) (range288 z hz) (range2392 z hz)

theorem range3322 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3322 (u3322 z) :=
  Exact.Interval.mul (Block025.row_sound (122 : Fin 128)) (range3320 z hz) (range3315 z hz)

theorem range3323 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3323 (u3323 z) :=
  Exact.Interval.mul (Block025.row_sound (123 : Fin 128)) (range3321 z hz) (range3253 z hz)

theorem range3324 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3324 (u3324 z) :=
  Exact.Interval.neg (Block025.row_sound (124 : Fin 128)) (range3323 z hz)

theorem range3325 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3325 (u3325 z) :=
  Exact.Interval.add (Block025.row_sound (125 : Fin 128)) (range3322 z hz) (range3324 z hz)

theorem range3326 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3326 (u3326 z) :=
  Exact.Interval.add (Block025.row_sound (126 : Fin 128)) (range290 z hz) (range615 z hz)

theorem range3327 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3327 (u3327 z) :=
  Exact.Interval.mul (Block025.row_sound (127 : Fin 128)) (range3241 z hz) (range616 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b12 b1880 b1882 b2188 b235 b238 b242 b246 b250 b254 b258 b262 b266 b270 b273 b276 b278 b280 b282 b284 b285 b286 b287 b288 b289 b290 b292 b294 b2991 b3006 b3007 b3096 b3097 b313 b315 b3196 b3197 b3212 b3235 b3241 b3326 b3327 b3328 b3329 b3330 b3331 b3332 b3333 b3334 b3335 b3336 b3337 b3338 b3339 b3340 b3341 b3342 b3343 b3344 b3345 b3346 b3347 b3348 b3349 b3350 b3351 b3352 b3353 b3354 b3355 b3356 b3357 b3358 b3359 b3360 b3361 b3362 b3363 b3364 b3365 b3366 b3367 b3368 b3369 b3370 b3371 b3372 b3373 b3374 b3375 b3376 b3377 b3378 b3379 b338 b3380 b3381 b3382 b3383 b3384 b3385 b3386 b3387 b3388 b3389 b3390 b3391 b3392 b3393 b3394 b3395 b3396 b3397 b3398 b3399 b3400 b3401 b3402 b3403 b3404 b3405 b3406 b3407 b3408 b3409 b3410 b3411 b3412 b3413 b3414 b3415 b3416 b3417 b3418 b3419 b3420 b3421 b3422 b3423 b3424 b3425 b3426 b3427 b3428 b3429 b3430 b3431 b3432 b3433 b3434 b3435 b3436 b3437 b3438 b3439 b3440 b3441 b3442 b3443 b3444 b3445 b3446 b3447 b3448 b3449 b3450 b3451 b3452 b3453 b3454 b3455 b347 b368 b370 b393 b4 b401 b402 b404 b614 b615 b647 b648 b649 b650)
open DiskCovering.N27.Upper.Circuit (u3328 u3329 u3330 u3331 u3332 u3333 u3334 u3335 u3336 u3337 u3338 u3339 u3340 u3341 u3342 u3343 u3344 u3345 u3346 u3347 u3348 u3349 u3350 u3351 u3352 u3353 u3354 u3355 u3356 u3357 u3358 u3359 u3360 u3361 u3362 u3363 u3364 u3365 u3366 u3367 u3368 u3369 u3370 u3371 u3372 u3373 u3374 u3375 u3376 u3377 u3378 u3379 u3380 u3381 u3382 u3383 u3384 u3385 u3386 u3387 u3388 u3389 u3390 u3391 u3392 u3393 u3394 u3395 u3396 u3397 u3398 u3399 u3400 u3401 u3402 u3403 u3404 u3405 u3406 u3407 u3408 u3409 u3410 u3411 u3412 u3413 u3414 u3415 u3416 u3417 u3418 u3419 u3420 u3421 u3422 u3423 u3424 u3425 u3426 u3427 u3428 u3429 u3430 u3431 u3432 u3433 u3434 u3435 u3436 u3437 u3438 u3439 u3440 u3441 u3442 u3443 u3444 u3445 u3446 u3447 u3448 u3449 u3450 u3451 u3452 u3453 u3454 u3455)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block026

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul b3326 b614 b3328,
  .neg b3328 b3329,
  .add b3327 b3329 b3330,
  .add b289 b615 b3331,
  .mul b3235 b3326 b3332,
  .mul b3331 b3241 b3333,
  .neg b3333 b3334,
  .add b3332 b3334 b3335,
  .add b250 b647 b3336,
  .add b292 b649 b3337,
  .mul b3336 b650 b3338,
  .mul b3337 b648 b3339,
  .neg b3339 b3340,
  .add b3338 b3340 b3341,
  .add b258 b647 b3342,
  .add b290 b649 b3343,
  .mul b3342 b3337 b3344,
  .mul b3343 b3336 b3345,
  .neg b3345 b3346,
  .add b3344 b3346 b3347,
  .mul b3096 b3197 b3348,
  .mul b3097 b3196 b3349,
  .neg b3349 b3350,
  .add b3348 b3350 b3351,
  .add b292 b2188 b3352,
  .mul b3212 b3007 b3353,
  .mul b3352 b3006 b3354,
  .neg b3354 b3355,
  .add b3353 b3355 b3356,
  .mul b235 b246 b3357,
  .mul b238 b242 b3358,
  .neg b3358 b3359,
  .add b3357 b3359 b3360,
  .mul b242 b254 b3361,
  .mul b246 b250 b3362,
  .neg b3362 b3363,
  .add b3361 b3363 b3364,
  .mul b250 b262 b3365,
  .mul b254 b258 b3366,
  .neg b3366 b3367,
  .add b3365 b3367 b3368,
  .mul b258 b270 b3369,
  .mul b262 b266 b3370,
  .neg b3370 b3371,
  .add b3369 b3371 b3372,
  .mul b266 b276 b3373,
  .mul b270 b273 b3374,
  .neg b3374 b3375,
  .add b3373 b3375 b3376,
  .mul b273 b280 b3377,
  .mul b276 b278 b3378,
  .neg b3378 b3379,
  .add b3377 b3379 b3380,
  .mul b278 b284 b3381,
  .mul b280 b282 b3382,
  .neg b3382 b3383,
  .add b3381 b3383 b3384,
  .mul b282 b285 b3385,
  .mul b284 b282 b3386,
  .neg b3386 b3387,
  .add b3385 b3387 b3388,
  .mul b282 b286 b3389,
  .mul b285 b278 b3390,
  .neg b3390 b3391,
  .add b3389 b3391 b3392,
  .mul b278 b288 b3393,
  .mul b286 b287 b3394,
  .neg b3394 b3395,
  .add b3393 b3395 b3396,
  .mul b287 b289 b3397,
  .mul b288 b266 b3398,
  .neg b3398 b3399,
  .add b3397 b3399 b3400,
  .mul b266 b290 b3401,
  .mul b289 b258 b3402,
  .neg b3402 b3403,
  .add b3401 b3403 b3404,
  .mul b258 b292 b3405,
  .mul b290 b250 b3406,
  .neg b3406 b3407,
  .add b3405 b3407 b3408,
  .mul b250 b294 b3409,
  .mul b292 b242 b3410,
  .neg b3410 b3411,
  .add b3409 b3411 b3412,
  .mul b242 b238 b3413,
  .mul b294 b235 b3414,
  .neg b3414 b3415,
  .add b3413 b3415 b3416,
  .mul b4 b4 b3417,
  .add b338 b313 b3418,
  .add b347 b315 b3419,
  .mul b3418 b3418 b3420,
  .mul b12 b3419 b3421,
  .mul b3421 b3419 b3422,
  .add b3420 b3422 b3423,
  .neg b3423 b3424,
  .add b3417 b3424 b3425,
  .add b347 b2991 b3426,
  .mul b12 b3426 b3427,
  .mul b3427 b3426 b3428,
  .add b3420 b3428 b3429,
  .neg b3429 b3430,
  .add b3417 b3430 b3431,
  .add b338 b1880 b3432,
  .add b347 b1882 b3433,
  .mul b3432 b3432 b3434,
  .mul b12 b3433 b3435,
  .mul b3435 b3433 b3436,
  .add b3434 b3436 b3437,
  .neg b3437 b3438,
  .add b3417 b3438 b3439,
  .add b393 b368 b3440,
  .add b401 b370 b3441,
  .mul b3440 b3440 b3442,
  .mul b12 b3441 b3443,
  .mul b3443 b3441 b3444,
  .add b3442 b3444 b3445,
  .neg b3445 b3446,
  .add b3417 b3446 b3447,
  .add b393 b402 b3448,
  .add b401 b404 b3449,
  .mul b3448 b3448 b3450,
  .mul b12 b3449 b3451,
  .mul b3451 b3449 b3452,
  .add b3450 b3452 b3453,
  .neg b3453 b3454,
  .add b3417 b3454 b3455]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block026

theorem range3328 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3328 (u3328 z) :=
  Exact.Interval.mul (Block026.row_sound (0 : Fin 128)) (range3326 z hz) (range614 z hz)

theorem range3329 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3329 (u3329 z) :=
  Exact.Interval.neg (Block026.row_sound (1 : Fin 128)) (range3328 z hz)

theorem range3330 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3330 (u3330 z) :=
  Exact.Interval.add (Block026.row_sound (2 : Fin 128)) (range3327 z hz) (range3329 z hz)

theorem range3331 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3331 (u3331 z) :=
  Exact.Interval.add (Block026.row_sound (3 : Fin 128)) (range289 z hz) (range615 z hz)

theorem range3332 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3332 (u3332 z) :=
  Exact.Interval.mul (Block026.row_sound (4 : Fin 128)) (range3235 z hz) (range3326 z hz)

theorem range3333 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3333 (u3333 z) :=
  Exact.Interval.mul (Block026.row_sound (5 : Fin 128)) (range3331 z hz) (range3241 z hz)

theorem range3334 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3334 (u3334 z) :=
  Exact.Interval.neg (Block026.row_sound (6 : Fin 128)) (range3333 z hz)

theorem range3335 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3335 (u3335 z) :=
  Exact.Interval.add (Block026.row_sound (7 : Fin 128)) (range3332 z hz) (range3334 z hz)

theorem range3336 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3336 (u3336 z) :=
  Exact.Interval.add (Block026.row_sound (8 : Fin 128)) (range250 z hz) (range647 z hz)

theorem range3337 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3337 (u3337 z) :=
  Exact.Interval.add (Block026.row_sound (9 : Fin 128)) (range292 z hz) (range649 z hz)

theorem range3338 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3338 (u3338 z) :=
  Exact.Interval.mul (Block026.row_sound (10 : Fin 128)) (range3336 z hz) (range650 z hz)

theorem range3339 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3339 (u3339 z) :=
  Exact.Interval.mul (Block026.row_sound (11 : Fin 128)) (range3337 z hz) (range648 z hz)

theorem range3340 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3340 (u3340 z) :=
  Exact.Interval.neg (Block026.row_sound (12 : Fin 128)) (range3339 z hz)

theorem range3341 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3341 (u3341 z) :=
  Exact.Interval.add (Block026.row_sound (13 : Fin 128)) (range3338 z hz) (range3340 z hz)

theorem range3342 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3342 (u3342 z) :=
  Exact.Interval.add (Block026.row_sound (14 : Fin 128)) (range258 z hz) (range647 z hz)

theorem range3343 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3343 (u3343 z) :=
  Exact.Interval.add (Block026.row_sound (15 : Fin 128)) (range290 z hz) (range649 z hz)

theorem range3344 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3344 (u3344 z) :=
  Exact.Interval.mul (Block026.row_sound (16 : Fin 128)) (range3342 z hz) (range3337 z hz)

theorem range3345 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3345 (u3345 z) :=
  Exact.Interval.mul (Block026.row_sound (17 : Fin 128)) (range3343 z hz) (range3336 z hz)

theorem range3346 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3346 (u3346 z) :=
  Exact.Interval.neg (Block026.row_sound (18 : Fin 128)) (range3345 z hz)

theorem range3347 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3347 (u3347 z) :=
  Exact.Interval.add (Block026.row_sound (19 : Fin 128)) (range3344 z hz) (range3346 z hz)

theorem range3348 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3348 (u3348 z) :=
  Exact.Interval.mul (Block026.row_sound (20 : Fin 128)) (range3096 z hz) (range3197 z hz)

theorem range3349 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3349 (u3349 z) :=
  Exact.Interval.mul (Block026.row_sound (21 : Fin 128)) (range3097 z hz) (range3196 z hz)

theorem range3350 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3350 (u3350 z) :=
  Exact.Interval.neg (Block026.row_sound (22 : Fin 128)) (range3349 z hz)

theorem range3351 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3351 (u3351 z) :=
  Exact.Interval.add (Block026.row_sound (23 : Fin 128)) (range3348 z hz) (range3350 z hz)

theorem range3352 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3352 (u3352 z) :=
  Exact.Interval.add (Block026.row_sound (24 : Fin 128)) (range292 z hz) (range2188 z hz)

theorem range3353 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3353 (u3353 z) :=
  Exact.Interval.mul (Block026.row_sound (25 : Fin 128)) (range3212 z hz) (range3007 z hz)

theorem range3354 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3354 (u3354 z) :=
  Exact.Interval.mul (Block026.row_sound (26 : Fin 128)) (range3352 z hz) (range3006 z hz)

theorem range3355 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3355 (u3355 z) :=
  Exact.Interval.neg (Block026.row_sound (27 : Fin 128)) (range3354 z hz)

theorem range3356 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3356 (u3356 z) :=
  Exact.Interval.add (Block026.row_sound (28 : Fin 128)) (range3353 z hz) (range3355 z hz)

theorem range3357 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3357 (u3357 z) :=
  Exact.Interval.mul (Block026.row_sound (29 : Fin 128)) (range235 z hz) (range246 z hz)

theorem range3358 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3358 (u3358 z) :=
  Exact.Interval.mul (Block026.row_sound (30 : Fin 128)) (range238 z hz) (range242 z hz)

theorem range3359 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3359 (u3359 z) :=
  Exact.Interval.neg (Block026.row_sound (31 : Fin 128)) (range3358 z hz)

theorem range3360 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3360 (u3360 z) :=
  Exact.Interval.add (Block026.row_sound (32 : Fin 128)) (range3357 z hz) (range3359 z hz)

theorem range3361 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3361 (u3361 z) :=
  Exact.Interval.mul (Block026.row_sound (33 : Fin 128)) (range242 z hz) (range254 z hz)

theorem range3362 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3362 (u3362 z) :=
  Exact.Interval.mul (Block026.row_sound (34 : Fin 128)) (range246 z hz) (range250 z hz)

theorem range3363 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3363 (u3363 z) :=
  Exact.Interval.neg (Block026.row_sound (35 : Fin 128)) (range3362 z hz)

theorem range3364 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3364 (u3364 z) :=
  Exact.Interval.add (Block026.row_sound (36 : Fin 128)) (range3361 z hz) (range3363 z hz)

theorem range3365 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3365 (u3365 z) :=
  Exact.Interval.mul (Block026.row_sound (37 : Fin 128)) (range250 z hz) (range262 z hz)

theorem range3366 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3366 (u3366 z) :=
  Exact.Interval.mul (Block026.row_sound (38 : Fin 128)) (range254 z hz) (range258 z hz)

theorem range3367 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3367 (u3367 z) :=
  Exact.Interval.neg (Block026.row_sound (39 : Fin 128)) (range3366 z hz)

theorem range3368 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3368 (u3368 z) :=
  Exact.Interval.add (Block026.row_sound (40 : Fin 128)) (range3365 z hz) (range3367 z hz)

theorem range3369 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3369 (u3369 z) :=
  Exact.Interval.mul (Block026.row_sound (41 : Fin 128)) (range258 z hz) (range270 z hz)

theorem range3370 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3370 (u3370 z) :=
  Exact.Interval.mul (Block026.row_sound (42 : Fin 128)) (range262 z hz) (range266 z hz)

theorem range3371 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3371 (u3371 z) :=
  Exact.Interval.neg (Block026.row_sound (43 : Fin 128)) (range3370 z hz)

theorem range3372 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3372 (u3372 z) :=
  Exact.Interval.add (Block026.row_sound (44 : Fin 128)) (range3369 z hz) (range3371 z hz)

theorem range3373 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3373 (u3373 z) :=
  Exact.Interval.mul (Block026.row_sound (45 : Fin 128)) (range266 z hz) (range276 z hz)

theorem range3374 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3374 (u3374 z) :=
  Exact.Interval.mul (Block026.row_sound (46 : Fin 128)) (range270 z hz) (range273 z hz)

theorem range3375 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3375 (u3375 z) :=
  Exact.Interval.neg (Block026.row_sound (47 : Fin 128)) (range3374 z hz)

theorem range3376 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3376 (u3376 z) :=
  Exact.Interval.add (Block026.row_sound (48 : Fin 128)) (range3373 z hz) (range3375 z hz)

theorem range3377 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3377 (u3377 z) :=
  Exact.Interval.mul (Block026.row_sound (49 : Fin 128)) (range273 z hz) (range280 z hz)

theorem range3378 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3378 (u3378 z) :=
  Exact.Interval.mul (Block026.row_sound (50 : Fin 128)) (range276 z hz) (range278 z hz)

theorem range3379 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3379 (u3379 z) :=
  Exact.Interval.neg (Block026.row_sound (51 : Fin 128)) (range3378 z hz)

theorem range3380 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3380 (u3380 z) :=
  Exact.Interval.add (Block026.row_sound (52 : Fin 128)) (range3377 z hz) (range3379 z hz)

theorem range3381 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3381 (u3381 z) :=
  Exact.Interval.mul (Block026.row_sound (53 : Fin 128)) (range278 z hz) (range284 z hz)

theorem range3382 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3382 (u3382 z) :=
  Exact.Interval.mul (Block026.row_sound (54 : Fin 128)) (range280 z hz) (range282 z hz)

theorem range3383 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3383 (u3383 z) :=
  Exact.Interval.neg (Block026.row_sound (55 : Fin 128)) (range3382 z hz)

theorem range3384 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3384 (u3384 z) :=
  Exact.Interval.add (Block026.row_sound (56 : Fin 128)) (range3381 z hz) (range3383 z hz)

theorem range3385 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3385 (u3385 z) :=
  Exact.Interval.mul (Block026.row_sound (57 : Fin 128)) (range282 z hz) (range285 z hz)

theorem range3386 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3386 (u3386 z) :=
  Exact.Interval.mul (Block026.row_sound (58 : Fin 128)) (range284 z hz) (range282 z hz)

theorem range3387 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3387 (u3387 z) :=
  Exact.Interval.neg (Block026.row_sound (59 : Fin 128)) (range3386 z hz)

theorem range3388 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3388 (u3388 z) :=
  Exact.Interval.add (Block026.row_sound (60 : Fin 128)) (range3385 z hz) (range3387 z hz)

theorem range3389 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3389 (u3389 z) :=
  Exact.Interval.mul (Block026.row_sound (61 : Fin 128)) (range282 z hz) (range286 z hz)

theorem range3390 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3390 (u3390 z) :=
  Exact.Interval.mul (Block026.row_sound (62 : Fin 128)) (range285 z hz) (range278 z hz)

theorem range3391 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3391 (u3391 z) :=
  Exact.Interval.neg (Block026.row_sound (63 : Fin 128)) (range3390 z hz)

theorem range3392 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3392 (u3392 z) :=
  Exact.Interval.add (Block026.row_sound (64 : Fin 128)) (range3389 z hz) (range3391 z hz)

theorem range3393 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3393 (u3393 z) :=
  Exact.Interval.mul (Block026.row_sound (65 : Fin 128)) (range278 z hz) (range288 z hz)

theorem range3394 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3394 (u3394 z) :=
  Exact.Interval.mul (Block026.row_sound (66 : Fin 128)) (range286 z hz) (range287 z hz)

theorem range3395 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3395 (u3395 z) :=
  Exact.Interval.neg (Block026.row_sound (67 : Fin 128)) (range3394 z hz)

theorem range3396 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3396 (u3396 z) :=
  Exact.Interval.add (Block026.row_sound (68 : Fin 128)) (range3393 z hz) (range3395 z hz)

theorem range3397 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3397 (u3397 z) :=
  Exact.Interval.mul (Block026.row_sound (69 : Fin 128)) (range287 z hz) (range289 z hz)

theorem range3398 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3398 (u3398 z) :=
  Exact.Interval.mul (Block026.row_sound (70 : Fin 128)) (range288 z hz) (range266 z hz)

theorem range3399 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3399 (u3399 z) :=
  Exact.Interval.neg (Block026.row_sound (71 : Fin 128)) (range3398 z hz)

theorem range3400 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3400 (u3400 z) :=
  Exact.Interval.add (Block026.row_sound (72 : Fin 128)) (range3397 z hz) (range3399 z hz)

theorem range3401 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3401 (u3401 z) :=
  Exact.Interval.mul (Block026.row_sound (73 : Fin 128)) (range266 z hz) (range290 z hz)

theorem range3402 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3402 (u3402 z) :=
  Exact.Interval.mul (Block026.row_sound (74 : Fin 128)) (range289 z hz) (range258 z hz)

theorem range3403 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3403 (u3403 z) :=
  Exact.Interval.neg (Block026.row_sound (75 : Fin 128)) (range3402 z hz)

theorem range3404 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3404 (u3404 z) :=
  Exact.Interval.add (Block026.row_sound (76 : Fin 128)) (range3401 z hz) (range3403 z hz)

theorem range3405 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3405 (u3405 z) :=
  Exact.Interval.mul (Block026.row_sound (77 : Fin 128)) (range258 z hz) (range292 z hz)

theorem range3406 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3406 (u3406 z) :=
  Exact.Interval.mul (Block026.row_sound (78 : Fin 128)) (range290 z hz) (range250 z hz)

theorem range3407 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3407 (u3407 z) :=
  Exact.Interval.neg (Block026.row_sound (79 : Fin 128)) (range3406 z hz)

theorem range3408 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3408 (u3408 z) :=
  Exact.Interval.add (Block026.row_sound (80 : Fin 128)) (range3405 z hz) (range3407 z hz)

theorem range3409 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3409 (u3409 z) :=
  Exact.Interval.mul (Block026.row_sound (81 : Fin 128)) (range250 z hz) (range294 z hz)

theorem range3410 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3410 (u3410 z) :=
  Exact.Interval.mul (Block026.row_sound (82 : Fin 128)) (range292 z hz) (range242 z hz)

theorem range3411 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3411 (u3411 z) :=
  Exact.Interval.neg (Block026.row_sound (83 : Fin 128)) (range3410 z hz)

theorem range3412 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3412 (u3412 z) :=
  Exact.Interval.add (Block026.row_sound (84 : Fin 128)) (range3409 z hz) (range3411 z hz)

theorem range3413 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3413 (u3413 z) :=
  Exact.Interval.mul (Block026.row_sound (85 : Fin 128)) (range242 z hz) (range238 z hz)

theorem range3414 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3414 (u3414 z) :=
  Exact.Interval.mul (Block026.row_sound (86 : Fin 128)) (range294 z hz) (range235 z hz)

theorem range3415 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3415 (u3415 z) :=
  Exact.Interval.neg (Block026.row_sound (87 : Fin 128)) (range3414 z hz)

theorem range3416 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3416 (u3416 z) :=
  Exact.Interval.add (Block026.row_sound (88 : Fin 128)) (range3413 z hz) (range3415 z hz)

theorem range3417 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3417 (u3417 z) :=
  Exact.Interval.mul (Block026.row_sound (89 : Fin 128)) (range4 z hz) (range4 z hz)

theorem range3418 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3418 (u3418 z) :=
  Exact.Interval.add (Block026.row_sound (90 : Fin 128)) (range338 z hz) (range313 z hz)

theorem range3419 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3419 (u3419 z) :=
  Exact.Interval.add (Block026.row_sound (91 : Fin 128)) (range347 z hz) (range315 z hz)

theorem range3420 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3420 (u3420 z) :=
  Exact.Interval.mul (Block026.row_sound (92 : Fin 128)) (range3418 z hz) (range3418 z hz)

theorem range3421 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3421 (u3421 z) :=
  Exact.Interval.mul (Block026.row_sound (93 : Fin 128)) (range12 z hz) (range3419 z hz)

theorem range3422 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3422 (u3422 z) :=
  Exact.Interval.mul (Block026.row_sound (94 : Fin 128)) (range3421 z hz) (range3419 z hz)

theorem range3423 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3423 (u3423 z) :=
  Exact.Interval.add (Block026.row_sound (95 : Fin 128)) (range3420 z hz) (range3422 z hz)

theorem range3424 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3424 (u3424 z) :=
  Exact.Interval.neg (Block026.row_sound (96 : Fin 128)) (range3423 z hz)

theorem range3425 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3425 (u3425 z) :=
  Exact.Interval.add (Block026.row_sound (97 : Fin 128)) (range3417 z hz) (range3424 z hz)

theorem range3426 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3426 (u3426 z) :=
  Exact.Interval.add (Block026.row_sound (98 : Fin 128)) (range347 z hz) (range2991 z hz)

theorem range3427 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3427 (u3427 z) :=
  Exact.Interval.mul (Block026.row_sound (99 : Fin 128)) (range12 z hz) (range3426 z hz)

theorem range3428 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3428 (u3428 z) :=
  Exact.Interval.mul (Block026.row_sound (100 : Fin 128)) (range3427 z hz) (range3426 z hz)

theorem range3429 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3429 (u3429 z) :=
  Exact.Interval.add (Block026.row_sound (101 : Fin 128)) (range3420 z hz) (range3428 z hz)

theorem range3430 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3430 (u3430 z) :=
  Exact.Interval.neg (Block026.row_sound (102 : Fin 128)) (range3429 z hz)

theorem range3431 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3431 (u3431 z) :=
  Exact.Interval.add (Block026.row_sound (103 : Fin 128)) (range3417 z hz) (range3430 z hz)

theorem range3432 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3432 (u3432 z) :=
  Exact.Interval.add (Block026.row_sound (104 : Fin 128)) (range338 z hz) (range1880 z hz)

theorem range3433 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3433 (u3433 z) :=
  Exact.Interval.add (Block026.row_sound (105 : Fin 128)) (range347 z hz) (range1882 z hz)

theorem range3434 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3434 (u3434 z) :=
  Exact.Interval.mul (Block026.row_sound (106 : Fin 128)) (range3432 z hz) (range3432 z hz)

theorem range3435 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3435 (u3435 z) :=
  Exact.Interval.mul (Block026.row_sound (107 : Fin 128)) (range12 z hz) (range3433 z hz)

theorem range3436 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3436 (u3436 z) :=
  Exact.Interval.mul (Block026.row_sound (108 : Fin 128)) (range3435 z hz) (range3433 z hz)

theorem range3437 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3437 (u3437 z) :=
  Exact.Interval.add (Block026.row_sound (109 : Fin 128)) (range3434 z hz) (range3436 z hz)

theorem range3438 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3438 (u3438 z) :=
  Exact.Interval.neg (Block026.row_sound (110 : Fin 128)) (range3437 z hz)

theorem range3439 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3439 (u3439 z) :=
  Exact.Interval.add (Block026.row_sound (111 : Fin 128)) (range3417 z hz) (range3438 z hz)

theorem range3440 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3440 (u3440 z) :=
  Exact.Interval.add (Block026.row_sound (112 : Fin 128)) (range393 z hz) (range368 z hz)

theorem range3441 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3441 (u3441 z) :=
  Exact.Interval.add (Block026.row_sound (113 : Fin 128)) (range401 z hz) (range370 z hz)

theorem range3442 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3442 (u3442 z) :=
  Exact.Interval.mul (Block026.row_sound (114 : Fin 128)) (range3440 z hz) (range3440 z hz)

theorem range3443 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3443 (u3443 z) :=
  Exact.Interval.mul (Block026.row_sound (115 : Fin 128)) (range12 z hz) (range3441 z hz)

theorem range3444 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3444 (u3444 z) :=
  Exact.Interval.mul (Block026.row_sound (116 : Fin 128)) (range3443 z hz) (range3441 z hz)

theorem range3445 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3445 (u3445 z) :=
  Exact.Interval.add (Block026.row_sound (117 : Fin 128)) (range3442 z hz) (range3444 z hz)

theorem range3446 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3446 (u3446 z) :=
  Exact.Interval.neg (Block026.row_sound (118 : Fin 128)) (range3445 z hz)

theorem range3447 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3447 (u3447 z) :=
  Exact.Interval.add (Block026.row_sound (119 : Fin 128)) (range3417 z hz) (range3446 z hz)

theorem range3448 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3448 (u3448 z) :=
  Exact.Interval.add (Block026.row_sound (120 : Fin 128)) (range393 z hz) (range402 z hz)

theorem range3449 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3449 (u3449 z) :=
  Exact.Interval.add (Block026.row_sound (121 : Fin 128)) (range401 z hz) (range404 z hz)

theorem range3450 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3450 (u3450 z) :=
  Exact.Interval.mul (Block026.row_sound (122 : Fin 128)) (range3448 z hz) (range3448 z hz)

theorem range3451 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3451 (u3451 z) :=
  Exact.Interval.mul (Block026.row_sound (123 : Fin 128)) (range12 z hz) (range3449 z hz)

theorem range3452 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3452 (u3452 z) :=
  Exact.Interval.mul (Block026.row_sound (124 : Fin 128)) (range3451 z hz) (range3449 z hz)

theorem range3453 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3453 (u3453 z) :=
  Exact.Interval.add (Block026.row_sound (125 : Fin 128)) (range3450 z hz) (range3452 z hz)

theorem range3454 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3454 (u3454 z) :=
  Exact.Interval.neg (Block026.row_sound (126 : Fin 128)) (range3453 z hz)

theorem range3455 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3455 (u3455 z) :=
  Exact.Interval.add (Block026.row_sound (127 : Fin 128)) (range3417 z hz) (range3454 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b12 b1304 b1417 b1419 b1517 b1519 b1573 b1684 b1686 b1782 b1805 b1807 b2392 b2499 b2690 b2798 b3417 b3456 b3457 b3458 b3459 b3460 b3461 b3462 b3463 b3464 b3465 b3466 b3467 b3468 b3469 b3470 b3471 b3472 b3473 b3474 b3475 b3476 b3477 b3478 b3479 b3480 b3481 b3482 b3483 b3484 b3485 b3486 b3487 b3488 b3489 b3490 b3491 b3492 b3493 b3494 b3495 b3496 b3497 b3498 b3499 b3500 b3501 b3502 b3503 b3504 b3505 b3506 b3507 b3508 b3509 b3510 b3511 b3512 b3513 b3514 b3515 b3516 b3517 b3518 b3519 b3520 b3521 b3522 b3523 b3524 b3525 b3526 b3527 b3528 b3529 b3530 b3531 b3532 b3533 b3534 b3535 b3536 b3537 b3538 b3539 b3540 b3541 b3542 b3543 b3544 b3545 b3546 b3547 b3548 b3549 b3550 b3551 b3552 b3553 b3554 b3555 b3556 b3557 b3558 b3559 b3560 b3561 b3562 b3563 b3564 b3565 b3566 b3567 b3568 b3569 b3570 b3571 b3572 b3573 b3574 b3575 b3576 b3577 b3578 b3579 b3580 b3581 b3582 b3583 b393 b401 b402 b404 b427 b435 b450 b452 b475 b483 b500 b502 b525 b533 b534 b536 b559 b567 b576 b578 b601 b609 b613)
open DiskCovering.N27.Upper.Circuit (u3456 u3457 u3458 u3459 u3460 u3461 u3462 u3463 u3464 u3465 u3466 u3467 u3468 u3469 u3470 u3471 u3472 u3473 u3474 u3475 u3476 u3477 u3478 u3479 u3480 u3481 u3482 u3483 u3484 u3485 u3486 u3487 u3488 u3489 u3490 u3491 u3492 u3493 u3494 u3495 u3496 u3497 u3498 u3499 u3500 u3501 u3502 u3503 u3504 u3505 u3506 u3507 u3508 u3509 u3510 u3511 u3512 u3513 u3514 u3515 u3516 u3517 u3518 u3519 u3520 u3521 u3522 u3523 u3524 u3525 u3526 u3527 u3528 u3529 u3530 u3531 u3532 u3533 u3534 u3535 u3536 u3537 u3538 u3539 u3540 u3541 u3542 u3543 u3544 u3545 u3546 u3547 u3548 u3549 u3550 u3551 u3552 u3553 u3554 u3555 u3556 u3557 u3558 u3559 u3560 u3561 u3562 u3563 u3564 u3565 u3566 u3567 u3568 u3569 u3570 u3571 u3572 u3573 u3574 u3575 u3576 u3577 u3578 u3579 u3580 u3581 u3582 u3583)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block027

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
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
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block027

theorem range3456 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3456 (u3456 z) :=
  Exact.Interval.add (Block027.row_sound (0 : Fin 128)) (range393 z hz) (range1805 z hz)

theorem range3457 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3457 (u3457 z) :=
  Exact.Interval.add (Block027.row_sound (1 : Fin 128)) (range401 z hz) (range1807 z hz)

theorem range3458 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3458 (u3458 z) :=
  Exact.Interval.mul (Block027.row_sound (2 : Fin 128)) (range3456 z hz) (range3456 z hz)

theorem range3459 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3459 (u3459 z) :=
  Exact.Interval.mul (Block027.row_sound (3 : Fin 128)) (range12 z hz) (range3457 z hz)

theorem range3460 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3460 (u3460 z) :=
  Exact.Interval.mul (Block027.row_sound (4 : Fin 128)) (range3459 z hz) (range3457 z hz)

theorem range3461 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3461 (u3461 z) :=
  Exact.Interval.add (Block027.row_sound (5 : Fin 128)) (range3458 z hz) (range3460 z hz)

theorem range3462 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3462 (u3462 z) :=
  Exact.Interval.neg (Block027.row_sound (6 : Fin 128)) (range3461 z hz)

theorem range3463 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3463 (u3463 z) :=
  Exact.Interval.add (Block027.row_sound (7 : Fin 128)) (range3417 z hz) (range3462 z hz)

theorem range3464 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3464 (u3464 z) :=
  Exact.Interval.add (Block027.row_sound (8 : Fin 128)) (range427 z hz) (range402 z hz)

theorem range3465 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3465 (u3465 z) :=
  Exact.Interval.add (Block027.row_sound (9 : Fin 128)) (range435 z hz) (range404 z hz)

theorem range3466 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3466 (u3466 z) :=
  Exact.Interval.mul (Block027.row_sound (10 : Fin 128)) (range3464 z hz) (range3464 z hz)

theorem range3467 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3467 (u3467 z) :=
  Exact.Interval.mul (Block027.row_sound (11 : Fin 128)) (range12 z hz) (range3465 z hz)

theorem range3468 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3468 (u3468 z) :=
  Exact.Interval.mul (Block027.row_sound (12 : Fin 128)) (range3467 z hz) (range3465 z hz)

theorem range3469 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3469 (u3469 z) :=
  Exact.Interval.add (Block027.row_sound (13 : Fin 128)) (range3466 z hz) (range3468 z hz)

theorem range3470 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3470 (u3470 z) :=
  Exact.Interval.neg (Block027.row_sound (14 : Fin 128)) (range3469 z hz)

theorem range3471 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3471 (u3471 z) :=
  Exact.Interval.add (Block027.row_sound (15 : Fin 128)) (range3417 z hz) (range3470 z hz)

theorem range3472 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3472 (u3472 z) :=
  Exact.Interval.add (Block027.row_sound (16 : Fin 128)) (range427 z hz) (range613 z hz)

theorem range3473 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3473 (u3473 z) :=
  Exact.Interval.add (Block027.row_sound (17 : Fin 128)) (range435 z hz) (range2798 z hz)

theorem range3474 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3474 (u3474 z) :=
  Exact.Interval.mul (Block027.row_sound (18 : Fin 128)) (range3472 z hz) (range3472 z hz)

theorem range3475 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3475 (u3475 z) :=
  Exact.Interval.mul (Block027.row_sound (19 : Fin 128)) (range12 z hz) (range3473 z hz)

theorem range3476 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3476 (u3476 z) :=
  Exact.Interval.mul (Block027.row_sound (20 : Fin 128)) (range3475 z hz) (range3473 z hz)

theorem range3477 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3477 (u3477 z) :=
  Exact.Interval.add (Block027.row_sound (21 : Fin 128)) (range3474 z hz) (range3476 z hz)

theorem range3478 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3478 (u3478 z) :=
  Exact.Interval.neg (Block027.row_sound (22 : Fin 128)) (range3477 z hz)

theorem range3479 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3479 (u3479 z) :=
  Exact.Interval.add (Block027.row_sound (23 : Fin 128)) (range3417 z hz) (range3478 z hz)

theorem range3480 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3480 (u3480 z) :=
  Exact.Interval.add (Block027.row_sound (24 : Fin 128)) (range427 z hz) (range1304 z hz)

theorem range3481 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3481 (u3481 z) :=
  Exact.Interval.add (Block027.row_sound (25 : Fin 128)) (range435 z hz) (range1782 z hz)

theorem range3482 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3482 (u3482 z) :=
  Exact.Interval.mul (Block027.row_sound (26 : Fin 128)) (range3480 z hz) (range3480 z hz)

theorem range3483 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3483 (u3483 z) :=
  Exact.Interval.mul (Block027.row_sound (27 : Fin 128)) (range12 z hz) (range3481 z hz)

theorem range3484 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3484 (u3484 z) :=
  Exact.Interval.mul (Block027.row_sound (28 : Fin 128)) (range3483 z hz) (range3481 z hz)

theorem range3485 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3485 (u3485 z) :=
  Exact.Interval.add (Block027.row_sound (29 : Fin 128)) (range3482 z hz) (range3484 z hz)

theorem range3486 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3486 (u3486 z) :=
  Exact.Interval.neg (Block027.row_sound (30 : Fin 128)) (range3485 z hz)

theorem range3487 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3487 (u3487 z) :=
  Exact.Interval.add (Block027.row_sound (31 : Fin 128)) (range3417 z hz) (range3486 z hz)

theorem range3488 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3488 (u3488 z) :=
  Exact.Interval.add (Block027.row_sound (32 : Fin 128)) (range475 z hz) (range450 z hz)

theorem range3489 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3489 (u3489 z) :=
  Exact.Interval.add (Block027.row_sound (33 : Fin 128)) (range483 z hz) (range452 z hz)

theorem range3490 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3490 (u3490 z) :=
  Exact.Interval.mul (Block027.row_sound (34 : Fin 128)) (range3488 z hz) (range3488 z hz)

theorem range3491 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3491 (u3491 z) :=
  Exact.Interval.mul (Block027.row_sound (35 : Fin 128)) (range12 z hz) (range3489 z hz)

theorem range3492 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3492 (u3492 z) :=
  Exact.Interval.mul (Block027.row_sound (36 : Fin 128)) (range3491 z hz) (range3489 z hz)

theorem range3493 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3493 (u3493 z) :=
  Exact.Interval.add (Block027.row_sound (37 : Fin 128)) (range3490 z hz) (range3492 z hz)

theorem range3494 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3494 (u3494 z) :=
  Exact.Interval.neg (Block027.row_sound (38 : Fin 128)) (range3493 z hz)

theorem range3495 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3495 (u3495 z) :=
  Exact.Interval.add (Block027.row_sound (39 : Fin 128)) (range3417 z hz) (range3494 z hz)

theorem range3496 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3496 (u3496 z) :=
  Exact.Interval.add (Block027.row_sound (40 : Fin 128)) (range475 z hz) (range576 z hz)

theorem range3497 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3497 (u3497 z) :=
  Exact.Interval.add (Block027.row_sound (41 : Fin 128)) (range483 z hz) (range2690 z hz)

theorem range3498 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3498 (u3498 z) :=
  Exact.Interval.mul (Block027.row_sound (42 : Fin 128)) (range3496 z hz) (range3496 z hz)

theorem range3499 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3499 (u3499 z) :=
  Exact.Interval.mul (Block027.row_sound (43 : Fin 128)) (range12 z hz) (range3497 z hz)

theorem range3500 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3500 (u3500 z) :=
  Exact.Interval.mul (Block027.row_sound (44 : Fin 128)) (range3499 z hz) (range3497 z hz)

theorem range3501 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3501 (u3501 z) :=
  Exact.Interval.add (Block027.row_sound (45 : Fin 128)) (range3498 z hz) (range3500 z hz)

theorem range3502 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3502 (u3502 z) :=
  Exact.Interval.neg (Block027.row_sound (46 : Fin 128)) (range3501 z hz)

theorem range3503 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3503 (u3503 z) :=
  Exact.Interval.add (Block027.row_sound (47 : Fin 128)) (range3417 z hz) (range3502 z hz)

theorem range3504 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3504 (u3504 z) :=
  Exact.Interval.add (Block027.row_sound (48 : Fin 128)) (range475 z hz) (range1684 z hz)

theorem range3505 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3505 (u3505 z) :=
  Exact.Interval.add (Block027.row_sound (49 : Fin 128)) (range483 z hz) (range1686 z hz)

theorem range3506 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3506 (u3506 z) :=
  Exact.Interval.mul (Block027.row_sound (50 : Fin 128)) (range3504 z hz) (range3504 z hz)

theorem range3507 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3507 (u3507 z) :=
  Exact.Interval.mul (Block027.row_sound (51 : Fin 128)) (range12 z hz) (range3505 z hz)

theorem range3508 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3508 (u3508 z) :=
  Exact.Interval.mul (Block027.row_sound (52 : Fin 128)) (range3507 z hz) (range3505 z hz)

theorem range3509 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3509 (u3509 z) :=
  Exact.Interval.add (Block027.row_sound (53 : Fin 128)) (range3506 z hz) (range3508 z hz)

theorem range3510 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3510 (u3510 z) :=
  Exact.Interval.neg (Block027.row_sound (54 : Fin 128)) (range3509 z hz)

theorem range3511 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3511 (u3511 z) :=
  Exact.Interval.add (Block027.row_sound (55 : Fin 128)) (range3417 z hz) (range3510 z hz)

theorem range3512 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3512 (u3512 z) :=
  Exact.Interval.add (Block027.row_sound (56 : Fin 128)) (range525 z hz) (range500 z hz)

theorem range3513 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3513 (u3513 z) :=
  Exact.Interval.add (Block027.row_sound (57 : Fin 128)) (range533 z hz) (range502 z hz)

theorem range3514 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3514 (u3514 z) :=
  Exact.Interval.mul (Block027.row_sound (58 : Fin 128)) (range3512 z hz) (range3512 z hz)

theorem range3515 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3515 (u3515 z) :=
  Exact.Interval.mul (Block027.row_sound (59 : Fin 128)) (range12 z hz) (range3513 z hz)

theorem range3516 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3516 (u3516 z) :=
  Exact.Interval.mul (Block027.row_sound (60 : Fin 128)) (range3515 z hz) (range3513 z hz)

theorem range3517 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3517 (u3517 z) :=
  Exact.Interval.add (Block027.row_sound (61 : Fin 128)) (range3514 z hz) (range3516 z hz)

theorem range3518 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3518 (u3518 z) :=
  Exact.Interval.neg (Block027.row_sound (62 : Fin 128)) (range3517 z hz)

theorem range3519 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3519 (u3519 z) :=
  Exact.Interval.add (Block027.row_sound (63 : Fin 128)) (range3417 z hz) (range3518 z hz)

theorem range3520 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3520 (u3520 z) :=
  Exact.Interval.add (Block027.row_sound (64 : Fin 128)) (range525 z hz) (range534 z hz)

theorem range3521 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3521 (u3521 z) :=
  Exact.Interval.add (Block027.row_sound (65 : Fin 128)) (range533 z hz) (range536 z hz)

theorem range3522 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3522 (u3522 z) :=
  Exact.Interval.mul (Block027.row_sound (66 : Fin 128)) (range3520 z hz) (range3520 z hz)

theorem range3523 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3523 (u3523 z) :=
  Exact.Interval.mul (Block027.row_sound (67 : Fin 128)) (range12 z hz) (range3521 z hz)

theorem range3524 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3524 (u3524 z) :=
  Exact.Interval.mul (Block027.row_sound (68 : Fin 128)) (range3523 z hz) (range3521 z hz)

theorem range3525 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3525 (u3525 z) :=
  Exact.Interval.add (Block027.row_sound (69 : Fin 128)) (range3522 z hz) (range3524 z hz)

theorem range3526 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3526 (u3526 z) :=
  Exact.Interval.neg (Block027.row_sound (70 : Fin 128)) (range3525 z hz)

theorem range3527 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3527 (u3527 z) :=
  Exact.Interval.add (Block027.row_sound (71 : Fin 128)) (range3417 z hz) (range3526 z hz)

theorem range3528 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3528 (u3528 z) :=
  Exact.Interval.add (Block027.row_sound (72 : Fin 128)) (range525 z hz) (range1517 z hz)

theorem range3529 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3529 (u3529 z) :=
  Exact.Interval.add (Block027.row_sound (73 : Fin 128)) (range533 z hz) (range1573 z hz)

theorem range3530 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3530 (u3530 z) :=
  Exact.Interval.mul (Block027.row_sound (74 : Fin 128)) (range3528 z hz) (range3528 z hz)

theorem range3531 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3531 (u3531 z) :=
  Exact.Interval.mul (Block027.row_sound (75 : Fin 128)) (range12 z hz) (range3529 z hz)

theorem range3532 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3532 (u3532 z) :=
  Exact.Interval.mul (Block027.row_sound (76 : Fin 128)) (range3531 z hz) (range3529 z hz)

theorem range3533 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3533 (u3533 z) :=
  Exact.Interval.add (Block027.row_sound (77 : Fin 128)) (range3530 z hz) (range3532 z hz)

theorem range3534 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3534 (u3534 z) :=
  Exact.Interval.neg (Block027.row_sound (78 : Fin 128)) (range3533 z hz)

theorem range3535 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3535 (u3535 z) :=
  Exact.Interval.add (Block027.row_sound (79 : Fin 128)) (range3417 z hz) (range3534 z hz)

theorem range3536 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3536 (u3536 z) :=
  Exact.Interval.add (Block027.row_sound (80 : Fin 128)) (range559 z hz) (range534 z hz)

theorem range3537 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3537 (u3537 z) :=
  Exact.Interval.add (Block027.row_sound (81 : Fin 128)) (range567 z hz) (range536 z hz)

theorem range3538 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3538 (u3538 z) :=
  Exact.Interval.mul (Block027.row_sound (82 : Fin 128)) (range3536 z hz) (range3536 z hz)

theorem range3539 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3539 (u3539 z) :=
  Exact.Interval.mul (Block027.row_sound (83 : Fin 128)) (range12 z hz) (range3537 z hz)

theorem range3540 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3540 (u3540 z) :=
  Exact.Interval.mul (Block027.row_sound (84 : Fin 128)) (range3539 z hz) (range3537 z hz)

theorem range3541 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3541 (u3541 z) :=
  Exact.Interval.add (Block027.row_sound (85 : Fin 128)) (range3538 z hz) (range3540 z hz)

theorem range3542 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3542 (u3542 z) :=
  Exact.Interval.neg (Block027.row_sound (86 : Fin 128)) (range3541 z hz)

theorem range3543 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3543 (u3543 z) :=
  Exact.Interval.add (Block027.row_sound (87 : Fin 128)) (range3417 z hz) (range3542 z hz)

theorem range3544 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3544 (u3544 z) :=
  Exact.Interval.add (Block027.row_sound (88 : Fin 128)) (range559 z hz) (range500 z hz)

theorem range3545 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3545 (u3545 z) :=
  Exact.Interval.add (Block027.row_sound (89 : Fin 128)) (range567 z hz) (range2499 z hz)

theorem range3546 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3546 (u3546 z) :=
  Exact.Interval.mul (Block027.row_sound (90 : Fin 128)) (range3544 z hz) (range3544 z hz)

theorem range3547 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3547 (u3547 z) :=
  Exact.Interval.mul (Block027.row_sound (91 : Fin 128)) (range12 z hz) (range3545 z hz)

theorem range3548 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3548 (u3548 z) :=
  Exact.Interval.mul (Block027.row_sound (92 : Fin 128)) (range3547 z hz) (range3545 z hz)

theorem range3549 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3549 (u3549 z) :=
  Exact.Interval.add (Block027.row_sound (93 : Fin 128)) (range3546 z hz) (range3548 z hz)

theorem range3550 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3550 (u3550 z) :=
  Exact.Interval.neg (Block027.row_sound (94 : Fin 128)) (range3549 z hz)

theorem range3551 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3551 (u3551 z) :=
  Exact.Interval.add (Block027.row_sound (95 : Fin 128)) (range3417 z hz) (range3550 z hz)

theorem range3552 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3552 (u3552 z) :=
  Exact.Interval.add (Block027.row_sound (96 : Fin 128)) (range559 z hz) (range1517 z hz)

theorem range3553 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3553 (u3553 z) :=
  Exact.Interval.add (Block027.row_sound (97 : Fin 128)) (range567 z hz) (range1519 z hz)

theorem range3554 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3554 (u3554 z) :=
  Exact.Interval.mul (Block027.row_sound (98 : Fin 128)) (range3552 z hz) (range3552 z hz)

theorem range3555 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3555 (u3555 z) :=
  Exact.Interval.mul (Block027.row_sound (99 : Fin 128)) (range12 z hz) (range3553 z hz)

theorem range3556 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3556 (u3556 z) :=
  Exact.Interval.mul (Block027.row_sound (100 : Fin 128)) (range3555 z hz) (range3553 z hz)

theorem range3557 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3557 (u3557 z) :=
  Exact.Interval.add (Block027.row_sound (101 : Fin 128)) (range3554 z hz) (range3556 z hz)

theorem range3558 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3558 (u3558 z) :=
  Exact.Interval.neg (Block027.row_sound (102 : Fin 128)) (range3557 z hz)

theorem range3559 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3559 (u3559 z) :=
  Exact.Interval.add (Block027.row_sound (103 : Fin 128)) (range3417 z hz) (range3558 z hz)

theorem range3560 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3560 (u3560 z) :=
  Exact.Interval.add (Block027.row_sound (104 : Fin 128)) (range601 z hz) (range576 z hz)

theorem range3561 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3561 (u3561 z) :=
  Exact.Interval.add (Block027.row_sound (105 : Fin 128)) (range609 z hz) (range578 z hz)

theorem range3562 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3562 (u3562 z) :=
  Exact.Interval.mul (Block027.row_sound (106 : Fin 128)) (range3560 z hz) (range3560 z hz)

theorem range3563 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3563 (u3563 z) :=
  Exact.Interval.mul (Block027.row_sound (107 : Fin 128)) (range12 z hz) (range3561 z hz)

theorem range3564 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3564 (u3564 z) :=
  Exact.Interval.mul (Block027.row_sound (108 : Fin 128)) (range3563 z hz) (range3561 z hz)

theorem range3565 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3565 (u3565 z) :=
  Exact.Interval.add (Block027.row_sound (109 : Fin 128)) (range3562 z hz) (range3564 z hz)

theorem range3566 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3566 (u3566 z) :=
  Exact.Interval.neg (Block027.row_sound (110 : Fin 128)) (range3565 z hz)

theorem range3567 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3567 (u3567 z) :=
  Exact.Interval.add (Block027.row_sound (111 : Fin 128)) (range3417 z hz) (range3566 z hz)

theorem range3568 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3568 (u3568 z) :=
  Exact.Interval.add (Block027.row_sound (112 : Fin 128)) (range601 z hz) (range450 z hz)

theorem range3569 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3569 (u3569 z) :=
  Exact.Interval.add (Block027.row_sound (113 : Fin 128)) (range609 z hz) (range2392 z hz)

theorem range3570 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3570 (u3570 z) :=
  Exact.Interval.mul (Block027.row_sound (114 : Fin 128)) (range3568 z hz) (range3568 z hz)

theorem range3571 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3571 (u3571 z) :=
  Exact.Interval.mul (Block027.row_sound (115 : Fin 128)) (range12 z hz) (range3569 z hz)

theorem range3572 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3572 (u3572 z) :=
  Exact.Interval.mul (Block027.row_sound (116 : Fin 128)) (range3571 z hz) (range3569 z hz)

theorem range3573 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3573 (u3573 z) :=
  Exact.Interval.add (Block027.row_sound (117 : Fin 128)) (range3570 z hz) (range3572 z hz)

theorem range3574 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3574 (u3574 z) :=
  Exact.Interval.neg (Block027.row_sound (118 : Fin 128)) (range3573 z hz)

theorem range3575 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3575 (u3575 z) :=
  Exact.Interval.add (Block027.row_sound (119 : Fin 128)) (range3417 z hz) (range3574 z hz)

theorem range3576 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3576 (u3576 z) :=
  Exact.Interval.add (Block027.row_sound (120 : Fin 128)) (range601 z hz) (range1417 z hz)

theorem range3577 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3577 (u3577 z) :=
  Exact.Interval.add (Block027.row_sound (121 : Fin 128)) (range609 z hz) (range1419 z hz)

theorem range3578 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3578 (u3578 z) :=
  Exact.Interval.mul (Block027.row_sound (122 : Fin 128)) (range3576 z hz) (range3576 z hz)

theorem range3579 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3579 (u3579 z) :=
  Exact.Interval.mul (Block027.row_sound (123 : Fin 128)) (range12 z hz) (range3577 z hz)

theorem range3580 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3580 (u3580 z) :=
  Exact.Interval.mul (Block027.row_sound (124 : Fin 128)) (range3579 z hz) (range3577 z hz)

theorem range3581 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3581 (u3581 z) :=
  Exact.Interval.add (Block027.row_sound (125 : Fin 128)) (range3578 z hz) (range3580 z hz)

theorem range3582 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3582 (u3582 z) :=
  Exact.Interval.neg (Block027.row_sound (126 : Fin 128)) (range3581 z hz)

theorem range3583 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3583 (u3583 z) :=
  Exact.Interval.add (Block027.row_sound (127 : Fin 128)) (range3417 z hz) (range3582 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b12 b1304 b1306 b1417 b1419 b1805 b1880 b1882 b2109 b2188 b3417 b3584 b3585 b3586 b3587 b3588 b3589 b3590 b3591 b3592 b3593 b3594 b3595 b3596 b3597 b3598 b3599 b3600 b3601 b3602 b3603 b3604 b3605 b3606 b3607 b3608 b3609 b3610 b3611 b3612 b3613 b3614 b3615 b3616 b3617 b3618 b3619 b3620 b3621 b3622 b3623 b3624 b3625 b3626 b3627 b3628 b3629 b3630 b3631 b3632 b3633 b3634 b3635 b3636 b3637 b3638 b3639 b3640 b3641 b3642 b3643 b3644 b3645 b3646 b3647 b3648 b3649 b3650 b3651 b3652 b3653 b3654 b3655 b3656 b3657 b3658 b3659 b3660 b3661 b3662 b3663 b3664 b3665 b3666 b3667 b3668 b3669 b3670 b3671 b3672 b3673 b3674 b3675 b3676 b3677 b3678 b3679 b368 b3680 b3681 b3682 b3683 b3684 b3685 b3686 b3687 b3688 b3689 b3690 b3691 b3692 b3693 b3694 b3695 b3696 b3697 b3698 b3699 b3700 b3701 b3702 b3703 b3704 b3705 b3706 b3707 b3708 b3709 b3710 b3711 b613 b615 b638 b646 b647 b649 b672 b680 b684 b686 b709 b717 b751 b759 b791 b799 b804 b806 b829 b837 b878 b880)
open DiskCovering.N27.Upper.Circuit (u3584 u3585 u3586 u3587 u3588 u3589 u3590 u3591 u3592 u3593 u3594 u3595 u3596 u3597 u3598 u3599 u3600 u3601 u3602 u3603 u3604 u3605 u3606 u3607 u3608 u3609 u3610 u3611 u3612 u3613 u3614 u3615 u3616 u3617 u3618 u3619 u3620 u3621 u3622 u3623 u3624 u3625 u3626 u3627 u3628 u3629 u3630 u3631 u3632 u3633 u3634 u3635 u3636 u3637 u3638 u3639 u3640 u3641 u3642 u3643 u3644 u3645 u3646 u3647 u3648 u3649 u3650 u3651 u3652 u3653 u3654 u3655 u3656 u3657 u3658 u3659 u3660 u3661 u3662 u3663 u3664 u3665 u3666 u3667 u3668 u3669 u3670 u3671 u3672 u3673 u3674 u3675 u3676 u3677 u3678 u3679 u3680 u3681 u3682 u3683 u3684 u3685 u3686 u3687 u3688 u3689 u3690 u3691 u3692 u3693 u3694 u3695 u3696 u3697 u3698 u3699 u3700 u3701 u3702 u3703 u3704 u3705 u3706 u3707 u3708 u3709 u3710 u3711)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block028

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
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
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block028

theorem range3584 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3584 (u3584 z) :=
  Exact.Interval.add (Block028.row_sound (0 : Fin 128)) (range638 z hz) (range613 z hz)

theorem range3585 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3585 (u3585 z) :=
  Exact.Interval.add (Block028.row_sound (1 : Fin 128)) (range646 z hz) (range615 z hz)

theorem range3586 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3586 (u3586 z) :=
  Exact.Interval.mul (Block028.row_sound (2 : Fin 128)) (range3584 z hz) (range3584 z hz)

theorem range3587 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3587 (u3587 z) :=
  Exact.Interval.mul (Block028.row_sound (3 : Fin 128)) (range12 z hz) (range3585 z hz)

theorem range3588 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3588 (u3588 z) :=
  Exact.Interval.mul (Block028.row_sound (4 : Fin 128)) (range3587 z hz) (range3585 z hz)

theorem range3589 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3589 (u3589 z) :=
  Exact.Interval.add (Block028.row_sound (5 : Fin 128)) (range3586 z hz) (range3588 z hz)

theorem range3590 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3590 (u3590 z) :=
  Exact.Interval.neg (Block028.row_sound (6 : Fin 128)) (range3589 z hz)

theorem range3591 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3591 (u3591 z) :=
  Exact.Interval.add (Block028.row_sound (7 : Fin 128)) (range3417 z hz) (range3590 z hz)

theorem range3592 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3592 (u3592 z) :=
  Exact.Interval.add (Block028.row_sound (8 : Fin 128)) (range638 z hz) (range647 z hz)

theorem range3593 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3593 (u3593 z) :=
  Exact.Interval.add (Block028.row_sound (9 : Fin 128)) (range646 z hz) (range649 z hz)

theorem range3594 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3594 (u3594 z) :=
  Exact.Interval.mul (Block028.row_sound (10 : Fin 128)) (range3592 z hz) (range3592 z hz)

theorem range3595 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3595 (u3595 z) :=
  Exact.Interval.mul (Block028.row_sound (11 : Fin 128)) (range12 z hz) (range3593 z hz)

theorem range3596 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3596 (u3596 z) :=
  Exact.Interval.mul (Block028.row_sound (12 : Fin 128)) (range3595 z hz) (range3593 z hz)

theorem range3597 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3597 (u3597 z) :=
  Exact.Interval.add (Block028.row_sound (13 : Fin 128)) (range3594 z hz) (range3596 z hz)

theorem range3598 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3598 (u3598 z) :=
  Exact.Interval.neg (Block028.row_sound (14 : Fin 128)) (range3597 z hz)

theorem range3599 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3599 (u3599 z) :=
  Exact.Interval.add (Block028.row_sound (15 : Fin 128)) (range3417 z hz) (range3598 z hz)

theorem range3600 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3600 (u3600 z) :=
  Exact.Interval.add (Block028.row_sound (16 : Fin 128)) (range638 z hz) (range1304 z hz)

theorem range3601 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3601 (u3601 z) :=
  Exact.Interval.add (Block028.row_sound (17 : Fin 128)) (range646 z hz) (range1306 z hz)

theorem range3602 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3602 (u3602 z) :=
  Exact.Interval.mul (Block028.row_sound (18 : Fin 128)) (range3600 z hz) (range3600 z hz)

theorem range3603 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3603 (u3603 z) :=
  Exact.Interval.mul (Block028.row_sound (19 : Fin 128)) (range12 z hz) (range3601 z hz)

theorem range3604 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3604 (u3604 z) :=
  Exact.Interval.mul (Block028.row_sound (20 : Fin 128)) (range3603 z hz) (range3601 z hz)

theorem range3605 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3605 (u3605 z) :=
  Exact.Interval.add (Block028.row_sound (21 : Fin 128)) (range3602 z hz) (range3604 z hz)

theorem range3606 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3606 (u3606 z) :=
  Exact.Interval.neg (Block028.row_sound (22 : Fin 128)) (range3605 z hz)

theorem range3607 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3607 (u3607 z) :=
  Exact.Interval.add (Block028.row_sound (23 : Fin 128)) (range3417 z hz) (range3606 z hz)

theorem range3608 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3608 (u3608 z) :=
  Exact.Interval.add (Block028.row_sound (24 : Fin 128)) (range672 z hz) (range647 z hz)

theorem range3609 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3609 (u3609 z) :=
  Exact.Interval.add (Block028.row_sound (25 : Fin 128)) (range680 z hz) (range649 z hz)

theorem range3610 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3610 (u3610 z) :=
  Exact.Interval.mul (Block028.row_sound (26 : Fin 128)) (range3608 z hz) (range3608 z hz)

theorem range3611 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3611 (u3611 z) :=
  Exact.Interval.mul (Block028.row_sound (27 : Fin 128)) (range12 z hz) (range3609 z hz)

theorem range3612 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3612 (u3612 z) :=
  Exact.Interval.mul (Block028.row_sound (28 : Fin 128)) (range3611 z hz) (range3609 z hz)

theorem range3613 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3613 (u3613 z) :=
  Exact.Interval.add (Block028.row_sound (29 : Fin 128)) (range3610 z hz) (range3612 z hz)

theorem range3614 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3614 (u3614 z) :=
  Exact.Interval.neg (Block028.row_sound (30 : Fin 128)) (range3613 z hz)

theorem range3615 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3615 (u3615 z) :=
  Exact.Interval.add (Block028.row_sound (31 : Fin 128)) (range3417 z hz) (range3614 z hz)

theorem range3616 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3616 (u3616 z) :=
  Exact.Interval.add (Block028.row_sound (32 : Fin 128)) (range672 z hz) (range368 z hz)

theorem range3617 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3617 (u3617 z) :=
  Exact.Interval.add (Block028.row_sound (33 : Fin 128)) (range680 z hz) (range2188 z hz)

theorem range3618 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3618 (u3618 z) :=
  Exact.Interval.mul (Block028.row_sound (34 : Fin 128)) (range3616 z hz) (range3616 z hz)

theorem range3619 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3619 (u3619 z) :=
  Exact.Interval.mul (Block028.row_sound (35 : Fin 128)) (range12 z hz) (range3617 z hz)

theorem range3620 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3620 (u3620 z) :=
  Exact.Interval.mul (Block028.row_sound (36 : Fin 128)) (range3619 z hz) (range3617 z hz)

theorem range3621 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3621 (u3621 z) :=
  Exact.Interval.add (Block028.row_sound (37 : Fin 128)) (range3618 z hz) (range3620 z hz)

theorem range3622 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3622 (u3622 z) :=
  Exact.Interval.neg (Block028.row_sound (38 : Fin 128)) (range3621 z hz)

theorem range3623 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3623 (u3623 z) :=
  Exact.Interval.add (Block028.row_sound (39 : Fin 128)) (range3417 z hz) (range3622 z hz)

theorem range3624 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3624 (u3624 z) :=
  Exact.Interval.add (Block028.row_sound (40 : Fin 128)) (range672 z hz) (range1805 z hz)

theorem range3625 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3625 (u3625 z) :=
  Exact.Interval.add (Block028.row_sound (41 : Fin 128)) (range680 z hz) (range2109 z hz)

theorem range3626 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3626 (u3626 z) :=
  Exact.Interval.mul (Block028.row_sound (42 : Fin 128)) (range3624 z hz) (range3624 z hz)

theorem range3627 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3627 (u3627 z) :=
  Exact.Interval.mul (Block028.row_sound (43 : Fin 128)) (range12 z hz) (range3625 z hz)

theorem range3628 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3628 (u3628 z) :=
  Exact.Interval.mul (Block028.row_sound (44 : Fin 128)) (range3627 z hz) (range3625 z hz)

theorem range3629 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3629 (u3629 z) :=
  Exact.Interval.add (Block028.row_sound (45 : Fin 128)) (range3626 z hz) (range3628 z hz)

theorem range3630 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3630 (u3630 z) :=
  Exact.Interval.neg (Block028.row_sound (46 : Fin 128)) (range3629 z hz)

theorem range3631 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3631 (u3631 z) :=
  Exact.Interval.add (Block028.row_sound (47 : Fin 128)) (range3417 z hz) (range3630 z hz)

theorem range3632 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3632 (u3632 z) :=
  Exact.Interval.add (Block028.row_sound (48 : Fin 128)) (range709 z hz) (range684 z hz)

theorem range3633 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3633 (u3633 z) :=
  Exact.Interval.add (Block028.row_sound (49 : Fin 128)) (range717 z hz) (range686 z hz)

theorem range3634 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3634 (u3634 z) :=
  Exact.Interval.mul (Block028.row_sound (50 : Fin 128)) (range3632 z hz) (range3632 z hz)

theorem range3635 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3635 (u3635 z) :=
  Exact.Interval.mul (Block028.row_sound (51 : Fin 128)) (range12 z hz) (range3633 z hz)

theorem range3636 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3636 (u3636 z) :=
  Exact.Interval.mul (Block028.row_sound (52 : Fin 128)) (range3635 z hz) (range3633 z hz)

theorem range3637 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3637 (u3637 z) :=
  Exact.Interval.add (Block028.row_sound (53 : Fin 128)) (range3634 z hz) (range3636 z hz)

theorem range3638 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3638 (u3638 z) :=
  Exact.Interval.neg (Block028.row_sound (54 : Fin 128)) (range3637 z hz)

theorem range3639 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3639 (u3639 z) :=
  Exact.Interval.add (Block028.row_sound (55 : Fin 128)) (range3417 z hz) (range3638 z hz)

theorem range3640 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3640 (u3640 z) :=
  Exact.Interval.add (Block028.row_sound (56 : Fin 128)) (range709 z hz) (range804 z hz)

theorem range3641 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3641 (u3641 z) :=
  Exact.Interval.add (Block028.row_sound (57 : Fin 128)) (range717 z hz) (range806 z hz)

theorem range3642 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3642 (u3642 z) :=
  Exact.Interval.mul (Block028.row_sound (58 : Fin 128)) (range3640 z hz) (range3640 z hz)

theorem range3643 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3643 (u3643 z) :=
  Exact.Interval.mul (Block028.row_sound (59 : Fin 128)) (range12 z hz) (range3641 z hz)

theorem range3644 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3644 (u3644 z) :=
  Exact.Interval.mul (Block028.row_sound (60 : Fin 128)) (range3643 z hz) (range3641 z hz)

theorem range3645 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3645 (u3645 z) :=
  Exact.Interval.add (Block028.row_sound (61 : Fin 128)) (range3642 z hz) (range3644 z hz)

theorem range3646 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3646 (u3646 z) :=
  Exact.Interval.neg (Block028.row_sound (62 : Fin 128)) (range3645 z hz)

theorem range3647 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3647 (u3647 z) :=
  Exact.Interval.add (Block028.row_sound (63 : Fin 128)) (range3417 z hz) (range3646 z hz)

theorem range3648 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3648 (u3648 z) :=
  Exact.Interval.add (Block028.row_sound (64 : Fin 128)) (range709 z hz) (range878 z hz)

theorem range3649 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3649 (u3649 z) :=
  Exact.Interval.add (Block028.row_sound (65 : Fin 128)) (range717 z hz) (range880 z hz)

theorem range3650 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3650 (u3650 z) :=
  Exact.Interval.mul (Block028.row_sound (66 : Fin 128)) (range3648 z hz) (range3648 z hz)

theorem range3651 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3651 (u3651 z) :=
  Exact.Interval.mul (Block028.row_sound (67 : Fin 128)) (range12 z hz) (range3649 z hz)

theorem range3652 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3652 (u3652 z) :=
  Exact.Interval.mul (Block028.row_sound (68 : Fin 128)) (range3651 z hz) (range3649 z hz)

theorem range3653 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3653 (u3653 z) :=
  Exact.Interval.add (Block028.row_sound (69 : Fin 128)) (range3650 z hz) (range3652 z hz)

theorem range3654 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3654 (u3654 z) :=
  Exact.Interval.neg (Block028.row_sound (70 : Fin 128)) (range3653 z hz)

theorem range3655 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3655 (u3655 z) :=
  Exact.Interval.add (Block028.row_sound (71 : Fin 128)) (range3417 z hz) (range3654 z hz)

theorem range3656 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3656 (u3656 z) :=
  Exact.Interval.add (Block028.row_sound (72 : Fin 128)) (range751 z hz) (range684 z hz)

theorem range3657 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3657 (u3657 z) :=
  Exact.Interval.add (Block028.row_sound (73 : Fin 128)) (range759 z hz) (range686 z hz)

theorem range3658 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3658 (u3658 z) :=
  Exact.Interval.mul (Block028.row_sound (74 : Fin 128)) (range3656 z hz) (range3656 z hz)

theorem range3659 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3659 (u3659 z) :=
  Exact.Interval.mul (Block028.row_sound (75 : Fin 128)) (range12 z hz) (range3657 z hz)

theorem range3660 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3660 (u3660 z) :=
  Exact.Interval.mul (Block028.row_sound (76 : Fin 128)) (range3659 z hz) (range3657 z hz)

theorem range3661 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3661 (u3661 z) :=
  Exact.Interval.add (Block028.row_sound (77 : Fin 128)) (range3658 z hz) (range3660 z hz)

theorem range3662 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3662 (u3662 z) :=
  Exact.Interval.neg (Block028.row_sound (78 : Fin 128)) (range3661 z hz)

theorem range3663 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3663 (u3663 z) :=
  Exact.Interval.add (Block028.row_sound (79 : Fin 128)) (range3417 z hz) (range3662 z hz)

theorem range3664 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3664 (u3664 z) :=
  Exact.Interval.add (Block028.row_sound (80 : Fin 128)) (range751 z hz) (range1805 z hz)

theorem range3665 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3665 (u3665 z) :=
  Exact.Interval.add (Block028.row_sound (81 : Fin 128)) (range759 z hz) (range2109 z hz)

theorem range3666 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3666 (u3666 z) :=
  Exact.Interval.mul (Block028.row_sound (82 : Fin 128)) (range3664 z hz) (range3664 z hz)

theorem range3667 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3667 (u3667 z) :=
  Exact.Interval.mul (Block028.row_sound (83 : Fin 128)) (range12 z hz) (range3665 z hz)

theorem range3668 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3668 (u3668 z) :=
  Exact.Interval.mul (Block028.row_sound (84 : Fin 128)) (range3667 z hz) (range3665 z hz)

theorem range3669 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3669 (u3669 z) :=
  Exact.Interval.add (Block028.row_sound (85 : Fin 128)) (range3666 z hz) (range3668 z hz)

theorem range3670 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3670 (u3670 z) :=
  Exact.Interval.neg (Block028.row_sound (86 : Fin 128)) (range3669 z hz)

theorem range3671 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3671 (u3671 z) :=
  Exact.Interval.add (Block028.row_sound (87 : Fin 128)) (range3417 z hz) (range3670 z hz)

theorem range3672 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3672 (u3672 z) :=
  Exact.Interval.add (Block028.row_sound (88 : Fin 128)) (range751 z hz) (range1880 z hz)

theorem range3673 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3673 (u3673 z) :=
  Exact.Interval.add (Block028.row_sound (89 : Fin 128)) (range759 z hz) (range1882 z hz)

theorem range3674 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3674 (u3674 z) :=
  Exact.Interval.mul (Block028.row_sound (90 : Fin 128)) (range3672 z hz) (range3672 z hz)

theorem range3675 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3675 (u3675 z) :=
  Exact.Interval.mul (Block028.row_sound (91 : Fin 128)) (range12 z hz) (range3673 z hz)

theorem range3676 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3676 (u3676 z) :=
  Exact.Interval.mul (Block028.row_sound (92 : Fin 128)) (range3675 z hz) (range3673 z hz)

theorem range3677 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3677 (u3677 z) :=
  Exact.Interval.add (Block028.row_sound (93 : Fin 128)) (range3674 z hz) (range3676 z hz)

theorem range3678 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3678 (u3678 z) :=
  Exact.Interval.neg (Block028.row_sound (94 : Fin 128)) (range3677 z hz)

theorem range3679 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3679 (u3679 z) :=
  Exact.Interval.add (Block028.row_sound (95 : Fin 128)) (range3417 z hz) (range3678 z hz)

theorem range3680 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3680 (u3680 z) :=
  Exact.Interval.add (Block028.row_sound (96 : Fin 128)) (range791 z hz) (range684 z hz)

theorem range3681 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3681 (u3681 z) :=
  Exact.Interval.add (Block028.row_sound (97 : Fin 128)) (range799 z hz) (range686 z hz)

theorem range3682 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3682 (u3682 z) :=
  Exact.Interval.mul (Block028.row_sound (98 : Fin 128)) (range3680 z hz) (range3680 z hz)

theorem range3683 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3683 (u3683 z) :=
  Exact.Interval.mul (Block028.row_sound (99 : Fin 128)) (range12 z hz) (range3681 z hz)

theorem range3684 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3684 (u3684 z) :=
  Exact.Interval.mul (Block028.row_sound (100 : Fin 128)) (range3683 z hz) (range3681 z hz)

theorem range3685 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3685 (u3685 z) :=
  Exact.Interval.add (Block028.row_sound (101 : Fin 128)) (range3682 z hz) (range3684 z hz)

theorem range3686 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3686 (u3686 z) :=
  Exact.Interval.neg (Block028.row_sound (102 : Fin 128)) (range3685 z hz)

theorem range3687 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3687 (u3687 z) :=
  Exact.Interval.add (Block028.row_sound (103 : Fin 128)) (range3417 z hz) (range3686 z hz)

theorem range3688 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3688 (u3688 z) :=
  Exact.Interval.add (Block028.row_sound (104 : Fin 128)) (range791 z hz) (range1417 z hz)

theorem range3689 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3689 (u3689 z) :=
  Exact.Interval.add (Block028.row_sound (105 : Fin 128)) (range799 z hz) (range1419 z hz)

theorem range3690 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3690 (u3690 z) :=
  Exact.Interval.mul (Block028.row_sound (106 : Fin 128)) (range3688 z hz) (range3688 z hz)

theorem range3691 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3691 (u3691 z) :=
  Exact.Interval.mul (Block028.row_sound (107 : Fin 128)) (range12 z hz) (range3689 z hz)

theorem range3692 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3692 (u3692 z) :=
  Exact.Interval.mul (Block028.row_sound (108 : Fin 128)) (range3691 z hz) (range3689 z hz)

theorem range3693 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3693 (u3693 z) :=
  Exact.Interval.add (Block028.row_sound (109 : Fin 128)) (range3690 z hz) (range3692 z hz)

theorem range3694 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3694 (u3694 z) :=
  Exact.Interval.neg (Block028.row_sound (110 : Fin 128)) (range3693 z hz)

theorem range3695 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3695 (u3695 z) :=
  Exact.Interval.add (Block028.row_sound (111 : Fin 128)) (range3417 z hz) (range3694 z hz)

theorem range3696 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3696 (u3696 z) :=
  Exact.Interval.add (Block028.row_sound (112 : Fin 128)) (range791 z hz) (range1304 z hz)

theorem range3697 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3697 (u3697 z) :=
  Exact.Interval.add (Block028.row_sound (113 : Fin 128)) (range799 z hz) (range1306 z hz)

theorem range3698 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3698 (u3698 z) :=
  Exact.Interval.mul (Block028.row_sound (114 : Fin 128)) (range3696 z hz) (range3696 z hz)

theorem range3699 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3699 (u3699 z) :=
  Exact.Interval.mul (Block028.row_sound (115 : Fin 128)) (range12 z hz) (range3697 z hz)

theorem range3700 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3700 (u3700 z) :=
  Exact.Interval.mul (Block028.row_sound (116 : Fin 128)) (range3699 z hz) (range3697 z hz)

theorem range3701 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3701 (u3701 z) :=
  Exact.Interval.add (Block028.row_sound (117 : Fin 128)) (range3698 z hz) (range3700 z hz)

theorem range3702 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3702 (u3702 z) :=
  Exact.Interval.neg (Block028.row_sound (118 : Fin 128)) (range3701 z hz)

theorem range3703 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3703 (u3703 z) :=
  Exact.Interval.add (Block028.row_sound (119 : Fin 128)) (range3417 z hz) (range3702 z hz)

theorem range3704 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3704 (u3704 z) :=
  Exact.Interval.add (Block028.row_sound (120 : Fin 128)) (range829 z hz) (range804 z hz)

theorem range3705 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3705 (u3705 z) :=
  Exact.Interval.add (Block028.row_sound (121 : Fin 128)) (range837 z hz) (range806 z hz)

theorem range3706 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3706 (u3706 z) :=
  Exact.Interval.mul (Block028.row_sound (122 : Fin 128)) (range3704 z hz) (range3704 z hz)

theorem range3707 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3707 (u3707 z) :=
  Exact.Interval.mul (Block028.row_sound (123 : Fin 128)) (range12 z hz) (range3705 z hz)

theorem range3708 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3708 (u3708 z) :=
  Exact.Interval.mul (Block028.row_sound (124 : Fin 128)) (range3707 z hz) (range3705 z hz)

theorem range3709 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3709 (u3709 z) :=
  Exact.Interval.add (Block028.row_sound (125 : Fin 128)) (range3706 z hz) (range3708 z hz)

theorem range3710 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3710 (u3710 z) :=
  Exact.Interval.neg (Block028.row_sound (126 : Fin 128)) (range3709 z hz)

theorem range3711 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3711 (u3711 z) :=
  Exact.Interval.add (Block028.row_sound (127 : Fin 128)) (range3417 z hz) (range3710 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b12 b1304 b1417 b1419 b1517 b1519 b1573 b1684 b1686 b1782 b1805 b1807 b1880 b1882 b3417 b3712 b3713 b3714 b3715 b3716 b3717 b3718 b3719 b3720 b3721 b3722 b3723 b3724 b3725 b3726 b3727 b3728 b3729 b3730 b3731 b3732 b3733 b3734 b3735 b3736 b3737 b3738 b3739 b3740 b3741 b3742 b3743 b3744 b3745 b3746 b3747 b3748 b3749 b3750 b3751 b3752 b3753 b3754 b3755 b3756 b3757 b3758 b3759 b3760 b3761 b3762 b3763 b3764 b3765 b3766 b3767 b3768 b3769 b3770 b3771 b3772 b3773 b3774 b3775 b3776 b3777 b3778 b3779 b3780 b3781 b3782 b3783 b3784 b3785 b3786 b3787 b3788 b3789 b3790 b3791 b3792 b3793 b3794 b3795 b3796 b3797 b3798 b3799 b804 b806 b829 b837 b869 b877 b878 b880 b903 b911 b936 b944)
open DiskCovering.N27.Upper.Circuit (u3712 u3713 u3714 u3715 u3716 u3717 u3718 u3719 u3720 u3721 u3722 u3723 u3724 u3725 u3726 u3727 u3728 u3729 u3730 u3731 u3732 u3733 u3734 u3735 u3736 u3737 u3738 u3739 u3740 u3741 u3742 u3743 u3744 u3745 u3746 u3747 u3748 u3749 u3750 u3751 u3752 u3753 u3754 u3755 u3756 u3757 u3758 u3759 u3760 u3761 u3762 u3763 u3764 u3765 u3766 u3767 u3768 u3769 u3770 u3771 u3772 u3773 u3774 u3775 u3776 u3777 u3778 u3779 u3780 u3781 u3782 u3783 u3784 u3785 u3786 u3787 u3788 u3789 u3790 u3791 u3792 u3793 u3794 u3795 u3796 u3797 u3798 u3799)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block029

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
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
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 88 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 88 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 88) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block029

theorem range3712 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3712 (u3712 z) :=
  Exact.Interval.add (Block029.row_sound (0 : Fin 88)) (range829 z hz) (range1880 z hz)

theorem range3713 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3713 (u3713 z) :=
  Exact.Interval.add (Block029.row_sound (1 : Fin 88)) (range837 z hz) (range1882 z hz)

theorem range3714 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3714 (u3714 z) :=
  Exact.Interval.mul (Block029.row_sound (2 : Fin 88)) (range3712 z hz) (range3712 z hz)

theorem range3715 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3715 (u3715 z) :=
  Exact.Interval.mul (Block029.row_sound (3 : Fin 88)) (range12 z hz) (range3713 z hz)

theorem range3716 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3716 (u3716 z) :=
  Exact.Interval.mul (Block029.row_sound (4 : Fin 88)) (range3715 z hz) (range3713 z hz)

theorem range3717 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3717 (u3717 z) :=
  Exact.Interval.add (Block029.row_sound (5 : Fin 88)) (range3714 z hz) (range3716 z hz)

theorem range3718 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3718 (u3718 z) :=
  Exact.Interval.neg (Block029.row_sound (6 : Fin 88)) (range3717 z hz)

theorem range3719 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3719 (u3719 z) :=
  Exact.Interval.add (Block029.row_sound (7 : Fin 88)) (range3417 z hz) (range3718 z hz)

theorem range3720 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3720 (u3720 z) :=
  Exact.Interval.add (Block029.row_sound (8 : Fin 88)) (range829 z hz) (range1805 z hz)

theorem range3721 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3721 (u3721 z) :=
  Exact.Interval.add (Block029.row_sound (9 : Fin 88)) (range837 z hz) (range1807 z hz)

theorem range3722 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3722 (u3722 z) :=
  Exact.Interval.mul (Block029.row_sound (10 : Fin 88)) (range3720 z hz) (range3720 z hz)

theorem range3723 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3723 (u3723 z) :=
  Exact.Interval.mul (Block029.row_sound (11 : Fin 88)) (range12 z hz) (range3721 z hz)

theorem range3724 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3724 (u3724 z) :=
  Exact.Interval.mul (Block029.row_sound (12 : Fin 88)) (range3723 z hz) (range3721 z hz)

theorem range3725 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3725 (u3725 z) :=
  Exact.Interval.add (Block029.row_sound (13 : Fin 88)) (range3722 z hz) (range3724 z hz)

theorem range3726 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3726 (u3726 z) :=
  Exact.Interval.neg (Block029.row_sound (14 : Fin 88)) (range3725 z hz)

theorem range3727 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3727 (u3727 z) :=
  Exact.Interval.add (Block029.row_sound (15 : Fin 88)) (range3417 z hz) (range3726 z hz)

theorem range3728 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3728 (u3728 z) :=
  Exact.Interval.add (Block029.row_sound (16 : Fin 88)) (range869 z hz) (range804 z hz)

theorem range3729 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3729 (u3729 z) :=
  Exact.Interval.add (Block029.row_sound (17 : Fin 88)) (range877 z hz) (range806 z hz)

theorem range3730 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3730 (u3730 z) :=
  Exact.Interval.mul (Block029.row_sound (18 : Fin 88)) (range3728 z hz) (range3728 z hz)

theorem range3731 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3731 (u3731 z) :=
  Exact.Interval.mul (Block029.row_sound (19 : Fin 88)) (range12 z hz) (range3729 z hz)

theorem range3732 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3732 (u3732 z) :=
  Exact.Interval.mul (Block029.row_sound (20 : Fin 88)) (range3731 z hz) (range3729 z hz)

theorem range3733 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3733 (u3733 z) :=
  Exact.Interval.add (Block029.row_sound (21 : Fin 88)) (range3730 z hz) (range3732 z hz)

theorem range3734 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3734 (u3734 z) :=
  Exact.Interval.neg (Block029.row_sound (22 : Fin 88)) (range3733 z hz)

theorem range3735 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3735 (u3735 z) :=
  Exact.Interval.add (Block029.row_sound (23 : Fin 88)) (range3417 z hz) (range3734 z hz)

theorem range3736 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3736 (u3736 z) :=
  Exact.Interval.add (Block029.row_sound (24 : Fin 88)) (range869 z hz) (range1304 z hz)

theorem range3737 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3737 (u3737 z) :=
  Exact.Interval.add (Block029.row_sound (25 : Fin 88)) (range877 z hz) (range1782 z hz)

theorem range3738 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3738 (u3738 z) :=
  Exact.Interval.mul (Block029.row_sound (26 : Fin 88)) (range3736 z hz) (range3736 z hz)

theorem range3739 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3739 (u3739 z) :=
  Exact.Interval.mul (Block029.row_sound (27 : Fin 88)) (range12 z hz) (range3737 z hz)

theorem range3740 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3740 (u3740 z) :=
  Exact.Interval.mul (Block029.row_sound (28 : Fin 88)) (range3739 z hz) (range3737 z hz)

theorem range3741 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3741 (u3741 z) :=
  Exact.Interval.add (Block029.row_sound (29 : Fin 88)) (range3738 z hz) (range3740 z hz)

theorem range3742 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3742 (u3742 z) :=
  Exact.Interval.neg (Block029.row_sound (30 : Fin 88)) (range3741 z hz)

theorem range3743 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3743 (u3743 z) :=
  Exact.Interval.add (Block029.row_sound (31 : Fin 88)) (range3417 z hz) (range3742 z hz)

theorem range3744 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3744 (u3744 z) :=
  Exact.Interval.add (Block029.row_sound (32 : Fin 88)) (range869 z hz) (range1684 z hz)

theorem range3745 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3745 (u3745 z) :=
  Exact.Interval.add (Block029.row_sound (33 : Fin 88)) (range877 z hz) (range1686 z hz)

theorem range3746 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3746 (u3746 z) :=
  Exact.Interval.mul (Block029.row_sound (34 : Fin 88)) (range3744 z hz) (range3744 z hz)

theorem range3747 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3747 (u3747 z) :=
  Exact.Interval.mul (Block029.row_sound (35 : Fin 88)) (range12 z hz) (range3745 z hz)

theorem range3748 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3748 (u3748 z) :=
  Exact.Interval.mul (Block029.row_sound (36 : Fin 88)) (range3747 z hz) (range3745 z hz)

theorem range3749 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3749 (u3749 z) :=
  Exact.Interval.add (Block029.row_sound (37 : Fin 88)) (range3746 z hz) (range3748 z hz)

theorem range3750 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3750 (u3750 z) :=
  Exact.Interval.neg (Block029.row_sound (38 : Fin 88)) (range3749 z hz)

theorem range3751 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3751 (u3751 z) :=
  Exact.Interval.add (Block029.row_sound (39 : Fin 88)) (range3417 z hz) (range3750 z hz)

theorem range3752 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3752 (u3752 z) :=
  Exact.Interval.add (Block029.row_sound (40 : Fin 88)) (range903 z hz) (range878 z hz)

theorem range3753 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3753 (u3753 z) :=
  Exact.Interval.add (Block029.row_sound (41 : Fin 88)) (range911 z hz) (range880 z hz)

theorem range3754 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3754 (u3754 z) :=
  Exact.Interval.mul (Block029.row_sound (42 : Fin 88)) (range3752 z hz) (range3752 z hz)

theorem range3755 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3755 (u3755 z) :=
  Exact.Interval.mul (Block029.row_sound (43 : Fin 88)) (range12 z hz) (range3753 z hz)

theorem range3756 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3756 (u3756 z) :=
  Exact.Interval.mul (Block029.row_sound (44 : Fin 88)) (range3755 z hz) (range3753 z hz)

theorem range3757 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3757 (u3757 z) :=
  Exact.Interval.add (Block029.row_sound (45 : Fin 88)) (range3754 z hz) (range3756 z hz)

theorem range3758 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3758 (u3758 z) :=
  Exact.Interval.neg (Block029.row_sound (46 : Fin 88)) (range3757 z hz)

theorem range3759 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3759 (u3759 z) :=
  Exact.Interval.add (Block029.row_sound (47 : Fin 88)) (range3417 z hz) (range3758 z hz)

theorem range3760 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3760 (u3760 z) :=
  Exact.Interval.add (Block029.row_sound (48 : Fin 88)) (range903 z hz) (range1684 z hz)

theorem range3761 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3761 (u3761 z) :=
  Exact.Interval.add (Block029.row_sound (49 : Fin 88)) (range911 z hz) (range1686 z hz)

theorem range3762 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3762 (u3762 z) :=
  Exact.Interval.mul (Block029.row_sound (50 : Fin 88)) (range3760 z hz) (range3760 z hz)

theorem range3763 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3763 (u3763 z) :=
  Exact.Interval.mul (Block029.row_sound (51 : Fin 88)) (range12 z hz) (range3761 z hz)

theorem range3764 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3764 (u3764 z) :=
  Exact.Interval.mul (Block029.row_sound (52 : Fin 88)) (range3763 z hz) (range3761 z hz)

theorem range3765 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3765 (u3765 z) :=
  Exact.Interval.add (Block029.row_sound (53 : Fin 88)) (range3762 z hz) (range3764 z hz)

theorem range3766 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3766 (u3766 z) :=
  Exact.Interval.neg (Block029.row_sound (54 : Fin 88)) (range3765 z hz)

theorem range3767 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3767 (u3767 z) :=
  Exact.Interval.add (Block029.row_sound (55 : Fin 88)) (range3417 z hz) (range3766 z hz)

theorem range3768 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3768 (u3768 z) :=
  Exact.Interval.add (Block029.row_sound (56 : Fin 88)) (range903 z hz) (range1517 z hz)

theorem range3769 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3769 (u3769 z) :=
  Exact.Interval.add (Block029.row_sound (57 : Fin 88)) (range911 z hz) (range1573 z hz)

theorem range3770 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3770 (u3770 z) :=
  Exact.Interval.mul (Block029.row_sound (58 : Fin 88)) (range3768 z hz) (range3768 z hz)

theorem range3771 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3771 (u3771 z) :=
  Exact.Interval.mul (Block029.row_sound (59 : Fin 88)) (range12 z hz) (range3769 z hz)

theorem range3772 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3772 (u3772 z) :=
  Exact.Interval.mul (Block029.row_sound (60 : Fin 88)) (range3771 z hz) (range3769 z hz)

theorem range3773 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3773 (u3773 z) :=
  Exact.Interval.add (Block029.row_sound (61 : Fin 88)) (range3770 z hz) (range3772 z hz)

theorem range3774 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3774 (u3774 z) :=
  Exact.Interval.neg (Block029.row_sound (62 : Fin 88)) (range3773 z hz)

theorem range3775 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3775 (u3775 z) :=
  Exact.Interval.add (Block029.row_sound (63 : Fin 88)) (range3417 z hz) (range3774 z hz)

theorem range3776 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3776 (u3776 z) :=
  Exact.Interval.add (Block029.row_sound (64 : Fin 88)) (range936 z hz) (range878 z hz)

theorem range3777 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3777 (u3777 z) :=
  Exact.Interval.add (Block029.row_sound (65 : Fin 88)) (range944 z hz) (range880 z hz)

theorem range3778 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3778 (u3778 z) :=
  Exact.Interval.mul (Block029.row_sound (66 : Fin 88)) (range3776 z hz) (range3776 z hz)

theorem range3779 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3779 (u3779 z) :=
  Exact.Interval.mul (Block029.row_sound (67 : Fin 88)) (range12 z hz) (range3777 z hz)

theorem range3780 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3780 (u3780 z) :=
  Exact.Interval.mul (Block029.row_sound (68 : Fin 88)) (range3779 z hz) (range3777 z hz)

theorem range3781 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3781 (u3781 z) :=
  Exact.Interval.add (Block029.row_sound (69 : Fin 88)) (range3778 z hz) (range3780 z hz)

theorem range3782 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3782 (u3782 z) :=
  Exact.Interval.neg (Block029.row_sound (70 : Fin 88)) (range3781 z hz)

theorem range3783 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3783 (u3783 z) :=
  Exact.Interval.add (Block029.row_sound (71 : Fin 88)) (range3417 z hz) (range3782 z hz)

theorem range3784 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3784 (u3784 z) :=
  Exact.Interval.add (Block029.row_sound (72 : Fin 88)) (range936 z hz) (range1517 z hz)

theorem range3785 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3785 (u3785 z) :=
  Exact.Interval.add (Block029.row_sound (73 : Fin 88)) (range944 z hz) (range1519 z hz)

theorem range3786 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3786 (u3786 z) :=
  Exact.Interval.mul (Block029.row_sound (74 : Fin 88)) (range3784 z hz) (range3784 z hz)

theorem range3787 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3787 (u3787 z) :=
  Exact.Interval.mul (Block029.row_sound (75 : Fin 88)) (range12 z hz) (range3785 z hz)

theorem range3788 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3788 (u3788 z) :=
  Exact.Interval.mul (Block029.row_sound (76 : Fin 88)) (range3787 z hz) (range3785 z hz)

theorem range3789 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3789 (u3789 z) :=
  Exact.Interval.add (Block029.row_sound (77 : Fin 88)) (range3786 z hz) (range3788 z hz)

theorem range3790 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3790 (u3790 z) :=
  Exact.Interval.neg (Block029.row_sound (78 : Fin 88)) (range3789 z hz)

theorem range3791 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3791 (u3791 z) :=
  Exact.Interval.add (Block029.row_sound (79 : Fin 88)) (range3417 z hz) (range3790 z hz)

theorem range3792 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3792 (u3792 z) :=
  Exact.Interval.add (Block029.row_sound (80 : Fin 88)) (range936 z hz) (range1417 z hz)

theorem range3793 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3793 (u3793 z) :=
  Exact.Interval.add (Block029.row_sound (81 : Fin 88)) (range944 z hz) (range1419 z hz)

theorem range3794 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3794 (u3794 z) :=
  Exact.Interval.mul (Block029.row_sound (82 : Fin 88)) (range3792 z hz) (range3792 z hz)

theorem range3795 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3795 (u3795 z) :=
  Exact.Interval.mul (Block029.row_sound (83 : Fin 88)) (range12 z hz) (range3793 z hz)

theorem range3796 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3796 (u3796 z) :=
  Exact.Interval.mul (Block029.row_sound (84 : Fin 88)) (range3795 z hz) (range3793 z hz)

theorem range3797 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3797 (u3797 z) :=
  Exact.Interval.add (Block029.row_sound (85 : Fin 88)) (range3794 z hz) (range3796 z hz)

theorem range3798 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3798 (u3798 z) :=
  Exact.Interval.neg (Block029.row_sound (86 : Fin 88)) (range3797 z hz)

theorem range3799 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3799 (u3799 z) :=
  Exact.Interval.add (Block029.row_sound (87 : Fin 88)) (range3417 z hz) (range3798 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end
