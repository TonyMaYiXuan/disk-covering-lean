module

public import DiskCovering.N27.Upper.Ranges.Block023
meta import DiskCovering.N27.Upper.Ranges.Block023
public import DiskCovering.N27.Upper.RangeData.Block024
meta import DiskCovering.N27.Upper.RangeData.Block024

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block024

def rows : Array IntervalCheckRow.Row := #[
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
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block024

theorem range3072 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3072 (u3072 z) :=
  Interval.mul (Block024.row_sound (0 : Fin 128)) (range3064 z hz) (range3069 z hz)

theorem range3073 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3073 (u3073 z) :=
  Interval.neg (Block024.row_sound (1 : Fin 128)) (range3072 z hz)

theorem range3074 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3074 (u3074 z) :=
  Interval.add (Block024.row_sound (2 : Fin 128)) (range3071 z hz) (range3073 z hz)

theorem range3075 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3075 (u3075 z) :=
  Interval.add (Block024.row_sound (3 : Fin 128)) (range289 z hz) (range1235 z hz)

theorem range3076 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3076 (u3076 z) :=
  Interval.mul (Block024.row_sound (4 : Fin 128)) (range3069 z hz) (range3075 z hz)

theorem range3077 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3077 (u3077 z) :=
  Interval.mul (Block024.row_sound (5 : Fin 128)) (range3070 z hz) (range3035 z hz)

theorem range3078 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3078 (u3078 z) :=
  Interval.neg (Block024.row_sound (6 : Fin 128)) (range3077 z hz)

theorem range3079 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3079 (u3079 z) :=
  Interval.add (Block024.row_sound (7 : Fin 128)) (range3076 z hz) (range3078 z hz)

theorem range3080 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3080 (u3080 z) :=
  Interval.add (Block024.row_sound (8 : Fin 128)) (range290 z hz) (range1235 z hz)

theorem range3081 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3081 (u3081 z) :=
  Interval.mul (Block024.row_sound (9 : Fin 128)) (range3035 z hz) (range3080 z hz)

theorem range3082 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3082 (u3082 z) :=
  Interval.mul (Block024.row_sound (10 : Fin 128)) (range3075 z hz) (range1234 z hz)

theorem range3083 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3083 (u3083 z) :=
  Interval.neg (Block024.row_sound (11 : Fin 128)) (range3082 z hz)

theorem range3084 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3084 (u3084 z) :=
  Interval.add (Block024.row_sound (12 : Fin 128)) (range3081 z hz) (range3083 z hz)

theorem range3085 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3085 (u3085 z) :=
  Interval.add (Block024.row_sound (13 : Fin 128)) (range292 z hz) (range1235 z hz)

theorem range3086 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3086 (u3086 z) :=
  Interval.mul (Block024.row_sound (14 : Fin 128)) (range1234 z hz) (range3085 z hz)

theorem range3087 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3087 (u3087 z) :=
  Interval.mul (Block024.row_sound (15 : Fin 128)) (range3080 z hz) (range3025 z hz)

theorem range3088 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3088 (u3088 z) :=
  Interval.neg (Block024.row_sound (16 : Fin 128)) (range3087 z hz)

theorem range3089 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3089 (u3089 z) :=
  Interval.add (Block024.row_sound (17 : Fin 128)) (range3086 z hz) (range3088 z hz)

theorem range3090 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3090 (u3090 z) :=
  Interval.add (Block024.row_sound (18 : Fin 128)) (range294 z hz) (range1235 z hz)

theorem range3091 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3091 (u3091 z) :=
  Interval.mul (Block024.row_sound (19 : Fin 128)) (range3025 z hz) (range3090 z hz)

theorem range3092 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3092 (u3092 z) :=
  Interval.mul (Block024.row_sound (20 : Fin 128)) (range3085 z hz) (range1243 z hz)

theorem range3093 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3093 (u3093 z) :=
  Interval.neg (Block024.row_sound (21 : Fin 128)) (range3092 z hz)

theorem range3094 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3094 (u3094 z) :=
  Interval.add (Block024.row_sound (22 : Fin 128)) (range3091 z hz) (range3093 z hz)

theorem range3095 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3095 (u3095 z) :=
  Interval.add (Block024.row_sound (23 : Fin 128)) (range185 z hz) (range315 z hz)

theorem range3096 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3096 (u3096 z) :=
  Interval.add (Block024.row_sound (24 : Fin 128)) (range124 z hz) (range313 z hz)

theorem range3097 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3097 (u3097 z) :=
  Interval.add (Block024.row_sound (25 : Fin 128)) (range141 z hz) (range315 z hz)

theorem range3098 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3098 (u3098 z) :=
  Interval.mul (Block024.row_sound (26 : Fin 128)) (range2990 z hz) (range3097 z hz)

theorem range3099 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3099 (u3099 z) :=
  Interval.mul (Block024.row_sound (27 : Fin 128)) (range3095 z hz) (range3096 z hz)

theorem range3100 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3100 (u3100 z) :=
  Interval.neg (Block024.row_sound (28 : Fin 128)) (range3099 z hz)

theorem range3101 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3101 (u3101 z) :=
  Interval.add (Block024.row_sound (29 : Fin 128)) (range3098 z hz) (range3100 z hz)

theorem range3102 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3102 (u3102 z) :=
  Interval.mul (Block024.row_sound (30 : Fin 128)) (range317 z hz) (range3095 z hz)

theorem range3103 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3103 (u3103 z) :=
  Interval.mul (Block024.row_sound (31 : Fin 128)) (range318 z hz) (range2990 z hz)

theorem range3104 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3104 (u3104 z) :=
  Interval.neg (Block024.row_sound (32 : Fin 128)) (range3103 z hz)

theorem range3105 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3105 (u3105 z) :=
  Interval.add (Block024.row_sound (33 : Fin 128)) (range3102 z hz) (range3104 z hz)

theorem range3106 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3106 (u3106 z) :=
  Interval.add (Block024.row_sound (34 : Fin 128)) (range128 z hz) (range2991 z hz)

theorem range3107 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3107 (u3107 z) :=
  Interval.add (Block024.row_sound (35 : Fin 128)) (range198 z hz) (range2991 z hz)

theorem range3108 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3108 (u3108 z) :=
  Interval.mul (Block024.row_sound (36 : Fin 128)) (range3096 z hz) (range3107 z hz)

theorem range3109 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3109 (u3109 z) :=
  Interval.mul (Block024.row_sound (37 : Fin 128)) (range3106 z hz) (range2990 z hz)

theorem range3110 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3110 (u3110 z) :=
  Interval.neg (Block024.row_sound (38 : Fin 128)) (range3109 z hz)

theorem range3111 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3111 (u3111 z) :=
  Interval.add (Block024.row_sound (39 : Fin 128)) (range3108 z hz) (range3110 z hz)

theorem range3112 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3112 (u3112 z) :=
  Interval.mul (Block024.row_sound (40 : Fin 128)) (range2990 z hz) (range3013 z hz)

theorem range3113 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3113 (u3113 z) :=
  Interval.mul (Block024.row_sound (41 : Fin 128)) (range3107 z hz) (range317 z hz)

theorem range3114 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3114 (u3114 z) :=
  Interval.neg (Block024.row_sound (42 : Fin 128)) (range3113 z hz)

theorem range3115 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3115 (u3115 z) :=
  Interval.add (Block024.row_sound (43 : Fin 128)) (range3112 z hz) (range3114 z hz)

theorem range3116 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3116 (u3116 z) :=
  Interval.mul (Block024.row_sound (44 : Fin 128)) (range406 z hz) (range2862 z hz)

theorem range3117 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3117 (u3117 z) :=
  Interval.mul (Block024.row_sound (45 : Fin 128)) (range407 z hz) (range2861 z hz)

theorem range3118 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3118 (u3118 z) :=
  Interval.neg (Block024.row_sound (46 : Fin 128)) (range3117 z hz)

theorem range3119 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3119 (u3119 z) :=
  Interval.add (Block024.row_sound (47 : Fin 128)) (range3116 z hz) (range3118 z hz)

theorem range3120 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3120 (u3120 z) :=
  Interval.add (Block024.row_sound (48 : Fin 128)) (range110 z hz) (range2798 z hz)

theorem range3121 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3121 (u3121 z) :=
  Interval.mul (Block024.row_sound (49 : Fin 128)) (range2301 z hz) (range2806 z hz)

theorem range3122 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3122 (u3122 z) :=
  Interval.mul (Block024.row_sound (50 : Fin 128)) (range3120 z hz) (range617 z hz)

theorem range3123 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3123 (u3123 z) :=
  Interval.neg (Block024.row_sound (51 : Fin 128)) (range3122 z hz)

theorem range3124 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3124 (u3124 z) :=
  Interval.add (Block024.row_sound (52 : Fin 128)) (range3121 z hz) (range3123 z hz)

theorem range3125 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3125 (u3125 z) :=
  Interval.mul (Block024.row_sound (53 : Fin 128)) (range454 z hz) (range2742 z hz)

theorem range3126 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3126 (u3126 z) :=
  Interval.mul (Block024.row_sound (54 : Fin 128)) (range455 z hz) (range2741 z hz)

theorem range3127 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3127 (u3127 z) :=
  Interval.neg (Block024.row_sound (55 : Fin 128)) (range3126 z hz)

theorem range3128 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3128 (u3128 z) :=
  Interval.add (Block024.row_sound (56 : Fin 128)) (range3125 z hz) (range3127 z hz)

theorem range3129 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3129 (u3129 z) :=
  Interval.add (Block024.row_sound (57 : Fin 128)) (range136 z hz) (range2690 z hz)

theorem range3130 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3130 (u3130 z) :=
  Interval.add (Block024.row_sound (58 : Fin 128)) (range200 z hz) (range2690 z hz)

theorem range3131 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3131 (u3131 z) :=
  Interval.mul (Block024.row_sound (59 : Fin 128)) (range2449 z hz) (range3130 z hz)

theorem range3132 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3132 (u3132 z) :=
  Interval.mul (Block024.row_sound (60 : Fin 128)) (range3129 z hz) (range2447 z hz)

theorem range3133 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3133 (u3133 z) :=
  Interval.neg (Block024.row_sound (61 : Fin 128)) (range3132 z hz)

theorem range3134 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3134 (u3134 z) :=
  Interval.add (Block024.row_sound (62 : Fin 128)) (range3131 z hz) (range3133 z hz)

theorem range3135 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3135 (u3135 z) :=
  Interval.mul (Block024.row_sound (63 : Fin 128)) (range2447 z hz) (range2698 z hz)

theorem range3136 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3136 (u3136 z) :=
  Interval.mul (Block024.row_sound (64 : Fin 128)) (range3130 z hz) (range2697 z hz)

theorem range3137 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3137 (u3137 z) :=
  Interval.neg (Block024.row_sound (65 : Fin 128)) (range3136 z hz)

theorem range3138 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3138 (u3138 z) :=
  Interval.add (Block024.row_sound (66 : Fin 128)) (range3135 z hz) (range3137 z hz)

theorem range3139 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3139 (u3139 z) :=
  Interval.mul (Block024.row_sound (67 : Fin 128)) (range538 z hz) (range2560 z hz)

theorem range3140 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3140 (u3140 z) :=
  Interval.mul (Block024.row_sound (68 : Fin 128)) (range539 z hz) (range538 z hz)

theorem range3141 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3141 (u3141 z) :=
  Interval.neg (Block024.row_sound (69 : Fin 128)) (range3140 z hz)

theorem range3142 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3142 (u3142 z) :=
  Interval.add (Block024.row_sound (70 : Fin 128)) (range3139 z hz) (range3141 z hz)

theorem range3143 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3143 (u3143 z) :=
  Interval.add (Block024.row_sound (71 : Fin 128)) (range114 z hz) (range2499 z hz)

theorem range3144 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3144 (u3144 z) :=
  Interval.mul (Block024.row_sound (72 : Fin 128)) (range2604 z hz) (range2506 z hz)

theorem range3145 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3145 (u3145 z) :=
  Interval.mul (Block024.row_sound (73 : Fin 128)) (range3143 z hz) (range504 z hz)

theorem range3146 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3146 (u3146 z) :=
  Interval.neg (Block024.row_sound (74 : Fin 128)) (range3145 z hz)

theorem range3147 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3147 (u3147 z) :=
  Interval.add (Block024.row_sound (75 : Fin 128)) (range3144 z hz) (range3146 z hz)

theorem range3148 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3148 (u3148 z) :=
  Interval.mul (Block024.row_sound (76 : Fin 128)) (range580 z hz) (range2448 z hz)

theorem range3149 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3149 (u3149 z) :=
  Interval.mul (Block024.row_sound (77 : Fin 128)) (range581 z hz) (range2447 z hz)

theorem range3150 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3150 (u3150 z) :=
  Interval.neg (Block024.row_sound (78 : Fin 128)) (range3149 z hz)

theorem range3151 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3151 (u3151 z) :=
  Interval.add (Block024.row_sound (79 : Fin 128)) (range3148 z hz) (range3150 z hz)

theorem range3152 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3152 (u3152 z) :=
  Interval.add (Block024.row_sound (80 : Fin 128)) (range139 z hz) (range2392 z hz)

theorem range3153 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3153 (u3153 z) :=
  Interval.add (Block024.row_sound (81 : Fin 128)) (range201 z hz) (range2392 z hz)

theorem range3154 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3154 (u3154 z) :=
  Interval.mul (Block024.row_sound (82 : Fin 128)) (range2743 z hz) (range3153 z hz)

theorem range3155 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3155 (u3155 z) :=
  Interval.mul (Block024.row_sound (83 : Fin 128)) (range3152 z hz) (range2741 z hz)

theorem range3156 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3156 (u3156 z) :=
  Interval.neg (Block024.row_sound (84 : Fin 128)) (range3155 z hz)

theorem range3157 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3157 (u3157 z) :=
  Interval.add (Block024.row_sound (85 : Fin 128)) (range3154 z hz) (range3156 z hz)

theorem range3158 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3158 (u3158 z) :=
  Interval.mul (Block024.row_sound (86 : Fin 128)) (range2741 z hz) (range2400 z hz)

theorem range3159 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3159 (u3159 z) :=
  Interval.mul (Block024.row_sound (87 : Fin 128)) (range3153 z hz) (range2399 z hz)

theorem range3160 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3160 (u3160 z) :=
  Interval.neg (Block024.row_sound (88 : Fin 128)) (range3159 z hz)

theorem range3161 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3161 (u3161 z) :=
  Interval.add (Block024.row_sound (89 : Fin 128)) (range3158 z hz) (range3160 z hz)

theorem range3162 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3162 (u3162 z) :=
  Interval.mul (Block024.row_sound (90 : Fin 128)) (range651 z hz) (range2255 z hz)

theorem range3163 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3163 (u3163 z) :=
  Interval.mul (Block024.row_sound (91 : Fin 128)) (range652 z hz) (range2254 z hz)

theorem range3164 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3164 (u3164 z) :=
  Interval.neg (Block024.row_sound (92 : Fin 128)) (range3163 z hz)

theorem range3165 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3165 (u3165 z) :=
  Interval.add (Block024.row_sound (93 : Fin 128)) (range3162 z hz) (range3164 z hz)

theorem range3166 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3166 (u3166 z) :=
  Interval.mul (Block024.row_sound (94 : Fin 128)) (range730 z hz) (range687 z hz)

theorem range3167 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3167 (u3167 z) :=
  Interval.mul (Block024.row_sound (95 : Fin 128)) (range731 z hz) (range685 z hz)

theorem range3168 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3168 (u3168 z) :=
  Interval.neg (Block024.row_sound (96 : Fin 128)) (range3167 z hz)

theorem range3169 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3169 (u3169 z) :=
  Interval.add (Block024.row_sound (97 : Fin 128)) (range3166 z hz) (range3168 z hz)

theorem range3170 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3170 (u3170 z) :=
  Interval.mul (Block024.row_sound (98 : Fin 128)) (range688 z hz) (range769 z hz)

theorem range3171 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3171 (u3171 z) :=
  Interval.mul (Block024.row_sound (99 : Fin 128)) (range689 z hz) (range768 z hz)

theorem range3172 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3172 (u3172 z) :=
  Interval.neg (Block024.row_sound (100 : Fin 128)) (range3171 z hz)

theorem range3173 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3173 (u3173 z) :=
  Interval.add (Block024.row_sound (101 : Fin 128)) (range3170 z hz) (range3172 z hz)

theorem range3174 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3174 (u3174 z) :=
  Interval.mul (Block024.row_sound (102 : Fin 128)) (range770 z hz) (range729 z hz)

theorem range3175 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3175 (u3175 z) :=
  Interval.mul (Block024.row_sound (103 : Fin 128)) (range771 z hz) (range728 z hz)

theorem range3176 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3176 (u3176 z) :=
  Interval.neg (Block024.row_sound (104 : Fin 128)) (range3175 z hz)

theorem range3177 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3177 (u3177 z) :=
  Interval.add (Block024.row_sound (105 : Fin 128)) (range3174 z hz) (range3176 z hz)

theorem range3178 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3178 (u3178 z) :=
  Interval.mul (Block024.row_sound (106 : Fin 128)) (range848 z hz) (range2080 z hz)

theorem range3179 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3179 (u3179 z) :=
  Interval.mul (Block024.row_sound (107 : Fin 128)) (range849 z hz) (range2079 z hz)

theorem range3180 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3180 (u3180 z) :=
  Interval.neg (Block024.row_sound (108 : Fin 128)) (range3179 z hz)

theorem range3181 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3181 (u3181 z) :=
  Interval.add (Block024.row_sound (109 : Fin 128)) (range3178 z hz) (range3180 z hz)

theorem range3182 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3182 (u3182 z) :=
  Interval.mul (Block024.row_sound (110 : Fin 128)) (range808 z hz) (range847 z hz)

theorem range3183 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3183 (u3183 z) :=
  Interval.mul (Block024.row_sound (111 : Fin 128)) (range809 z hz) (range846 z hz)

theorem range3184 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3184 (u3184 z) :=
  Interval.neg (Block024.row_sound (112 : Fin 128)) (range3183 z hz)

theorem range3185 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3185 (u3185 z) :=
  Interval.add (Block024.row_sound (113 : Fin 128)) (range3182 z hz) (range3184 z hz)

theorem range3186 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3186 (u3186 z) :=
  Interval.mul (Block024.row_sound (114 : Fin 128)) (range882 z hz) (range915 z hz)

theorem range3187 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3187 (u3187 z) :=
  Interval.mul (Block024.row_sound (115 : Fin 128)) (range883 z hz) (range882 z hz)

theorem range3188 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3188 (u3188 z) :=
  Interval.neg (Block024.row_sound (116 : Fin 128)) (range3187 z hz)

theorem range3189 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3189 (u3189 z) :=
  Interval.add (Block024.row_sound (117 : Fin 128)) (range3186 z hz) (range3188 z hz)

theorem range3190 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3190 (u3190 z) :=
  Interval.add (Block024.row_sound (118 : Fin 128)) (range235 z hz) (range313 z hz)

theorem range3191 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3191 (u3191 z) :=
  Interval.add (Block024.row_sound (119 : Fin 128)) (range238 z hz) (range315 z hz)

theorem range3192 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3192 (u3192 z) :=
  Interval.mul (Block024.row_sound (120 : Fin 128)) (range3190 z hz) (range316 z hz)

theorem range3193 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3193 (u3193 z) :=
  Interval.mul (Block024.row_sound (121 : Fin 128)) (range3191 z hz) (range314 z hz)

theorem range3194 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3194 (u3194 z) :=
  Interval.neg (Block024.row_sound (122 : Fin 128)) (range3193 z hz)

theorem range3195 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3195 (u3195 z) :=
  Interval.add (Block024.row_sound (123 : Fin 128)) (range3192 z hz) (range3194 z hz)

theorem range3196 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3196 (u3196 z) :=
  Interval.add (Block024.row_sound (124 : Fin 128)) (range242 z hz) (range313 z hz)

theorem range3197 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3197 (u3197 z) :=
  Interval.add (Block024.row_sound (125 : Fin 128)) (range294 z hz) (range315 z hz)

theorem range3198 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3198 (u3198 z) :=
  Interval.mul (Block024.row_sound (126 : Fin 128)) (range3196 z hz) (range3191 z hz)

theorem range3199 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3199 (u3199 z) :=
  Interval.mul (Block024.row_sound (127 : Fin 128)) (range3197 z hz) (range3190 z hz)

end DiskCovering.N27.Upper.Circuit
