module

public import DiskCovering.N27.Upper.Ranges.Block024
meta import DiskCovering.N27.Upper.Ranges.Block024
public import DiskCovering.N27.Upper.RangeData.Block025
meta import DiskCovering.N27.Upper.RangeData.Block025

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block025

def rows : Array IntervalCheckRow.Row := #[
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
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block025

theorem range3200 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3200 (u3200 z) :=
  Interval.neg (Block025.row_sound (0 : Fin 128)) (range3199 z hz)

theorem range3201 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3201 (u3201 z) :=
  Interval.add (Block025.row_sound (1 : Fin 128)) (range3198 z hz) (range3200 z hz)

theorem range3202 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3202 (u3202 z) :=
  Interval.add (Block025.row_sound (2 : Fin 128)) (range246 z hz) (range2991 z hz)

theorem range3203 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3203 (u3203 z) :=
  Interval.mul (Block025.row_sound (3 : Fin 128)) (range3196 z hz) (range3106 z hz)

theorem range3204 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3204 (u3204 z) :=
  Interval.mul (Block025.row_sound (4 : Fin 128)) (range3202 z hz) (range3096 z hz)

theorem range3205 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3205 (u3205 z) :=
  Interval.neg (Block025.row_sound (5 : Fin 128)) (range3204 z hz)

theorem range3206 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3206 (u3206 z) :=
  Interval.add (Block025.row_sound (6 : Fin 128)) (range3203 z hz) (range3205 z hz)

theorem range3207 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3207 (u3207 z) :=
  Interval.add (Block025.row_sound (7 : Fin 128)) (range238 z hz) (range2991 z hz)

theorem range3208 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3208 (u3208 z) :=
  Interval.mul (Block025.row_sound (8 : Fin 128)) (range3190 z hz) (range3202 z hz)

theorem range3209 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3209 (u3209 z) :=
  Interval.mul (Block025.row_sound (9 : Fin 128)) (range3207 z hz) (range3196 z hz)

theorem range3210 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3210 (u3210 z) :=
  Interval.neg (Block025.row_sound (10 : Fin 128)) (range3209 z hz)

theorem range3211 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3211 (u3211 z) :=
  Interval.add (Block025.row_sound (11 : Fin 128)) (range3208 z hz) (range3210 z hz)

theorem range3212 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3212 (u3212 z) :=
  Interval.add (Block025.row_sound (12 : Fin 128)) (range250 z hz) (range368 z hz)

theorem range3213 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3213 (u3213 z) :=
  Interval.add (Block025.row_sound (13 : Fin 128)) (range254 z hz) (range370 z hz)

theorem range3214 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3214 (u3214 z) :=
  Interval.mul (Block025.row_sound (14 : Fin 128)) (range3212 z hz) (range371 z hz)

theorem range3215 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3215 (u3215 z) :=
  Interval.mul (Block025.row_sound (15 : Fin 128)) (range3213 z hz) (range369 z hz)

theorem range3216 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3216 (u3216 z) :=
  Interval.neg (Block025.row_sound (16 : Fin 128)) (range3215 z hz)

theorem range3217 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3217 (u3217 z) :=
  Interval.add (Block025.row_sound (17 : Fin 128)) (range3214 z hz) (range3216 z hz)

theorem range3218 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3218 (u3218 z) :=
  Interval.add (Block025.row_sound (18 : Fin 128)) (range246 z hz) (range370 z hz)

theorem range3219 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3219 (u3219 z) :=
  Interval.mul (Block025.row_sound (19 : Fin 128)) (range3006 z hz) (range3213 z hz)

theorem range3220 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3220 (u3220 z) :=
  Interval.mul (Block025.row_sound (20 : Fin 128)) (range3218 z hz) (range3212 z hz)

theorem range3221 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3221 (u3221 z) :=
  Interval.neg (Block025.row_sound (21 : Fin 128)) (range3220 z hz)

theorem range3222 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3222 (u3222 z) :=
  Interval.add (Block025.row_sound (22 : Fin 128)) (range3219 z hz) (range3221 z hz)

theorem range3223 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3223 (u3223 z) :=
  Interval.add (Block025.row_sound (23 : Fin 128)) (range258 z hz) (range402 z hz)

theorem range3224 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3224 (u3224 z) :=
  Interval.add (Block025.row_sound (24 : Fin 128)) (range262 z hz) (range404 z hz)

theorem range3225 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3225 (u3225 z) :=
  Interval.mul (Block025.row_sound (25 : Fin 128)) (range3223 z hz) (range405 z hz)

theorem range3226 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3226 (u3226 z) :=
  Interval.mul (Block025.row_sound (26 : Fin 128)) (range3224 z hz) (range403 z hz)

theorem range3227 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3227 (u3227 z) :=
  Interval.neg (Block025.row_sound (27 : Fin 128)) (range3226 z hz)

theorem range3228 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3228 (u3228 z) :=
  Interval.add (Block025.row_sound (28 : Fin 128)) (range3225 z hz) (range3227 z hz)

theorem range3229 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3229 (u3229 z) :=
  Interval.add (Block025.row_sound (29 : Fin 128)) (range250 z hz) (range402 z hz)

theorem range3230 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3230 (u3230 z) :=
  Interval.add (Block025.row_sound (30 : Fin 128)) (range254 z hz) (range404 z hz)

theorem range3231 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3231 (u3231 z) :=
  Interval.mul (Block025.row_sound (31 : Fin 128)) (range3229 z hz) (range3224 z hz)

theorem range3232 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3232 (u3232 z) :=
  Interval.mul (Block025.row_sound (32 : Fin 128)) (range3230 z hz) (range3223 z hz)

theorem range3233 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3233 (u3233 z) :=
  Interval.neg (Block025.row_sound (33 : Fin 128)) (range3232 z hz)

theorem range3234 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3234 (u3234 z) :=
  Interval.add (Block025.row_sound (34 : Fin 128)) (range3231 z hz) (range3233 z hz)

theorem range3235 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3235 (u3235 z) :=
  Interval.add (Block025.row_sound (35 : Fin 128)) (range266 z hz) (range613 z hz)

theorem range3236 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3236 (u3236 z) :=
  Interval.add (Block025.row_sound (36 : Fin 128)) (range270 z hz) (range2798 z hz)

theorem range3237 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3237 (u3237 z) :=
  Interval.mul (Block025.row_sound (37 : Fin 128)) (range3235 z hz) (range3120 z hz)

theorem range3238 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3238 (u3238 z) :=
  Interval.mul (Block025.row_sound (38 : Fin 128)) (range3236 z hz) (range2301 z hz)

theorem range3239 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3239 (u3239 z) :=
  Interval.neg (Block025.row_sound (39 : Fin 128)) (range3238 z hz)

theorem range3240 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3240 (u3240 z) :=
  Interval.add (Block025.row_sound (40 : Fin 128)) (range3237 z hz) (range3239 z hz)

theorem range3241 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3241 (u3241 z) :=
  Interval.add (Block025.row_sound (41 : Fin 128)) (range258 z hz) (range613 z hz)

theorem range3242 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3242 (u3242 z) :=
  Interval.add (Block025.row_sound (42 : Fin 128)) (range262 z hz) (range2798 z hz)

theorem range3243 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3243 (u3243 z) :=
  Interval.mul (Block025.row_sound (43 : Fin 128)) (range3241 z hz) (range3236 z hz)

theorem range3244 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3244 (u3244 z) :=
  Interval.mul (Block025.row_sound (44 : Fin 128)) (range3242 z hz) (range3235 z hz)

theorem range3245 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3245 (u3245 z) :=
  Interval.neg (Block025.row_sound (45 : Fin 128)) (range3244 z hz)

theorem range3246 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3246 (u3246 z) :=
  Interval.add (Block025.row_sound (46 : Fin 128)) (range3243 z hz) (range3245 z hz)

theorem range3247 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3247 (u3247 z) :=
  Interval.add (Block025.row_sound (47 : Fin 128)) (range273 z hz) (range450 z hz)

theorem range3248 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3248 (u3248 z) :=
  Interval.add (Block025.row_sound (48 : Fin 128)) (range276 z hz) (range452 z hz)

theorem range3249 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3249 (u3249 z) :=
  Interval.mul (Block025.row_sound (49 : Fin 128)) (range3247 z hz) (range453 z hz)

theorem range3250 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3250 (u3250 z) :=
  Interval.mul (Block025.row_sound (50 : Fin 128)) (range3248 z hz) (range451 z hz)

theorem range3251 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3251 (u3251 z) :=
  Interval.neg (Block025.row_sound (51 : Fin 128)) (range3250 z hz)

theorem range3252 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3252 (u3252 z) :=
  Interval.add (Block025.row_sound (52 : Fin 128)) (range3249 z hz) (range3251 z hz)

theorem range3253 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3253 (u3253 z) :=
  Interval.add (Block025.row_sound (53 : Fin 128)) (range266 z hz) (range450 z hz)

theorem range3254 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3254 (u3254 z) :=
  Interval.add (Block025.row_sound (54 : Fin 128)) (range270 z hz) (range452 z hz)

theorem range3255 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3255 (u3255 z) :=
  Interval.mul (Block025.row_sound (55 : Fin 128)) (range3253 z hz) (range3248 z hz)

theorem range3256 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3256 (u3256 z) :=
  Interval.mul (Block025.row_sound (56 : Fin 128)) (range3254 z hz) (range3247 z hz)

theorem range3257 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3257 (u3257 z) :=
  Interval.neg (Block025.row_sound (57 : Fin 128)) (range3256 z hz)

theorem range3258 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3258 (u3258 z) :=
  Interval.add (Block025.row_sound (58 : Fin 128)) (range3255 z hz) (range3257 z hz)

theorem range3259 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3259 (u3259 z) :=
  Interval.add (Block025.row_sound (59 : Fin 128)) (range278 z hz) (range576 z hz)

theorem range3260 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3260 (u3260 z) :=
  Interval.add (Block025.row_sound (60 : Fin 128)) (range280 z hz) (range2690 z hz)

theorem range3261 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3261 (u3261 z) :=
  Interval.mul (Block025.row_sound (61 : Fin 128)) (range3259 z hz) (range3129 z hz)

theorem range3262 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3262 (u3262 z) :=
  Interval.mul (Block025.row_sound (62 : Fin 128)) (range3260 z hz) (range2449 z hz)

theorem range3263 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3263 (u3263 z) :=
  Interval.neg (Block025.row_sound (63 : Fin 128)) (range3262 z hz)

theorem range3264 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3264 (u3264 z) :=
  Interval.add (Block025.row_sound (64 : Fin 128)) (range3261 z hz) (range3263 z hz)

theorem range3265 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3265 (u3265 z) :=
  Interval.add (Block025.row_sound (65 : Fin 128)) (range273 z hz) (range576 z hz)

theorem range3266 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3266 (u3266 z) :=
  Interval.add (Block025.row_sound (66 : Fin 128)) (range276 z hz) (range2690 z hz)

theorem range3267 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3267 (u3267 z) :=
  Interval.mul (Block025.row_sound (67 : Fin 128)) (range3265 z hz) (range3260 z hz)

theorem range3268 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3268 (u3268 z) :=
  Interval.mul (Block025.row_sound (68 : Fin 128)) (range3266 z hz) (range3259 z hz)

theorem range3269 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3269 (u3269 z) :=
  Interval.neg (Block025.row_sound (69 : Fin 128)) (range3268 z hz)

theorem range3270 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3270 (u3270 z) :=
  Interval.add (Block025.row_sound (70 : Fin 128)) (range3267 z hz) (range3269 z hz)

theorem range3271 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3271 (u3271 z) :=
  Interval.add (Block025.row_sound (71 : Fin 128)) (range282 z hz) (range500 z hz)

theorem range3272 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3272 (u3272 z) :=
  Interval.add (Block025.row_sound (72 : Fin 128)) (range284 z hz) (range502 z hz)

theorem range3273 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3273 (u3273 z) :=
  Interval.mul (Block025.row_sound (73 : Fin 128)) (range3271 z hz) (range503 z hz)

theorem range3274 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3274 (u3274 z) :=
  Interval.mul (Block025.row_sound (74 : Fin 128)) (range3272 z hz) (range501 z hz)

theorem range3275 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3275 (u3275 z) :=
  Interval.neg (Block025.row_sound (75 : Fin 128)) (range3274 z hz)

theorem range3276 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3276 (u3276 z) :=
  Interval.add (Block025.row_sound (76 : Fin 128)) (range3273 z hz) (range3275 z hz)

theorem range3277 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3277 (u3277 z) :=
  Interval.add (Block025.row_sound (77 : Fin 128)) (range278 z hz) (range500 z hz)

theorem range3278 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3278 (u3278 z) :=
  Interval.add (Block025.row_sound (78 : Fin 128)) (range280 z hz) (range502 z hz)

theorem range3279 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3279 (u3279 z) :=
  Interval.mul (Block025.row_sound (79 : Fin 128)) (range3277 z hz) (range3272 z hz)

theorem range3280 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3280 (u3280 z) :=
  Interval.mul (Block025.row_sound (80 : Fin 128)) (range3278 z hz) (range3271 z hz)

theorem range3281 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3281 (u3281 z) :=
  Interval.neg (Block025.row_sound (81 : Fin 128)) (range3280 z hz)

theorem range3282 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3282 (u3282 z) :=
  Interval.add (Block025.row_sound (82 : Fin 128)) (range3279 z hz) (range3281 z hz)

theorem range3283 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3283 (u3283 z) :=
  Interval.add (Block025.row_sound (83 : Fin 128)) (range282 z hz) (range534 z hz)

theorem range3284 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3284 (u3284 z) :=
  Interval.add (Block025.row_sound (84 : Fin 128)) (range285 z hz) (range536 z hz)

theorem range3285 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3285 (u3285 z) :=
  Interval.mul (Block025.row_sound (85 : Fin 128)) (range3283 z hz) (range537 z hz)

theorem range3286 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3286 (u3286 z) :=
  Interval.mul (Block025.row_sound (86 : Fin 128)) (range3284 z hz) (range535 z hz)

theorem range3287 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3287 (u3287 z) :=
  Interval.neg (Block025.row_sound (87 : Fin 128)) (range3286 z hz)

theorem range3288 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3288 (u3288 z) :=
  Interval.add (Block025.row_sound (88 : Fin 128)) (range3285 z hz) (range3287 z hz)

theorem range3289 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3289 (u3289 z) :=
  Interval.add (Block025.row_sound (89 : Fin 128)) (range284 z hz) (range536 z hz)

theorem range3290 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3290 (u3290 z) :=
  Interval.mul (Block025.row_sound (90 : Fin 128)) (range3283 z hz) (range3284 z hz)

theorem range3291 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3291 (u3291 z) :=
  Interval.mul (Block025.row_sound (91 : Fin 128)) (range3289 z hz) (range3283 z hz)

theorem range3292 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3292 (u3292 z) :=
  Interval.neg (Block025.row_sound (92 : Fin 128)) (range3291 z hz)

theorem range3293 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3293 (u3293 z) :=
  Interval.add (Block025.row_sound (93 : Fin 128)) (range3290 z hz) (range3292 z hz)

theorem range3294 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3294 (u3294 z) :=
  Interval.add (Block025.row_sound (94 : Fin 128)) (range286 z hz) (range2499 z hz)

theorem range3295 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3295 (u3295 z) :=
  Interval.mul (Block025.row_sound (95 : Fin 128)) (range3277 z hz) (range3143 z hz)

theorem range3296 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3296 (u3296 z) :=
  Interval.mul (Block025.row_sound (96 : Fin 128)) (range3294 z hz) (range2604 z hz)

theorem range3297 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3297 (u3297 z) :=
  Interval.neg (Block025.row_sound (97 : Fin 128)) (range3296 z hz)

theorem range3298 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3298 (u3298 z) :=
  Interval.add (Block025.row_sound (98 : Fin 128)) (range3295 z hz) (range3297 z hz)

theorem range3299 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3299 (u3299 z) :=
  Interval.add (Block025.row_sound (99 : Fin 128)) (range285 z hz) (range2499 z hz)

theorem range3300 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3300 (u3300 z) :=
  Interval.mul (Block025.row_sound (100 : Fin 128)) (range3271 z hz) (range3294 z hz)

theorem range3301 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3301 (u3301 z) :=
  Interval.mul (Block025.row_sound (101 : Fin 128)) (range3299 z hz) (range3277 z hz)

theorem range3302 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3302 (u3302 z) :=
  Interval.neg (Block025.row_sound (102 : Fin 128)) (range3301 z hz)

theorem range3303 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3303 (u3303 z) :=
  Interval.add (Block025.row_sound (103 : Fin 128)) (range3300 z hz) (range3302 z hz)

theorem range3304 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3304 (u3304 z) :=
  Interval.add (Block025.row_sound (104 : Fin 128)) (range287 z hz) (range576 z hz)

theorem range3305 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3305 (u3305 z) :=
  Interval.add (Block025.row_sound (105 : Fin 128)) (range288 z hz) (range578 z hz)

theorem range3306 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3306 (u3306 z) :=
  Interval.mul (Block025.row_sound (106 : Fin 128)) (range3304 z hz) (range579 z hz)

theorem range3307 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3307 (u3307 z) :=
  Interval.mul (Block025.row_sound (107 : Fin 128)) (range3305 z hz) (range577 z hz)

theorem range3308 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3308 (u3308 z) :=
  Interval.neg (Block025.row_sound (108 : Fin 128)) (range3307 z hz)

theorem range3309 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3309 (u3309 z) :=
  Interval.add (Block025.row_sound (109 : Fin 128)) (range3306 z hz) (range3308 z hz)

theorem range3310 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3310 (u3310 z) :=
  Interval.add (Block025.row_sound (110 : Fin 128)) (range286 z hz) (range578 z hz)

theorem range3311 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3311 (u3311 z) :=
  Interval.mul (Block025.row_sound (111 : Fin 128)) (range3259 z hz) (range3305 z hz)

theorem range3312 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3312 (u3312 z) :=
  Interval.mul (Block025.row_sound (112 : Fin 128)) (range3310 z hz) (range3304 z hz)

theorem range3313 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3313 (u3313 z) :=
  Interval.neg (Block025.row_sound (113 : Fin 128)) (range3312 z hz)

theorem range3314 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3314 (u3314 z) :=
  Interval.add (Block025.row_sound (114 : Fin 128)) (range3311 z hz) (range3313 z hz)

theorem range3315 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3315 (u3315 z) :=
  Interval.add (Block025.row_sound (115 : Fin 128)) (range289 z hz) (range2392 z hz)

theorem range3316 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3316 (u3316 z) :=
  Interval.mul (Block025.row_sound (116 : Fin 128)) (range3253 z hz) (range3152 z hz)

theorem range3317 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3317 (u3317 z) :=
  Interval.mul (Block025.row_sound (117 : Fin 128)) (range3315 z hz) (range2743 z hz)

theorem range3318 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3318 (u3318 z) :=
  Interval.neg (Block025.row_sound (118 : Fin 128)) (range3317 z hz)

theorem range3319 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3319 (u3319 z) :=
  Interval.add (Block025.row_sound (119 : Fin 128)) (range3316 z hz) (range3318 z hz)

theorem range3320 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3320 (u3320 z) :=
  Interval.add (Block025.row_sound (120 : Fin 128)) (range287 z hz) (range450 z hz)

theorem range3321 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3321 (u3321 z) :=
  Interval.add (Block025.row_sound (121 : Fin 128)) (range288 z hz) (range2392 z hz)

theorem range3322 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3322 (u3322 z) :=
  Interval.mul (Block025.row_sound (122 : Fin 128)) (range3320 z hz) (range3315 z hz)

theorem range3323 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3323 (u3323 z) :=
  Interval.mul (Block025.row_sound (123 : Fin 128)) (range3321 z hz) (range3253 z hz)

theorem range3324 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3324 (u3324 z) :=
  Interval.neg (Block025.row_sound (124 : Fin 128)) (range3323 z hz)

theorem range3325 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3325 (u3325 z) :=
  Interval.add (Block025.row_sound (125 : Fin 128)) (range3322 z hz) (range3324 z hz)

theorem range3326 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3326 (u3326 z) :=
  Interval.add (Block025.row_sound (126 : Fin 128)) (range290 z hz) (range615 z hz)

theorem range3327 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3327 (u3327 z) :=
  Interval.mul (Block025.row_sound (127 : Fin 128)) (range3241 z hz) (range616 z hz)

end DiskCovering.N27.Upper.Circuit
