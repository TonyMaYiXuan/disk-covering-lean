module

public import DiskCovering.N27.Upper.Ranges.Block025
meta import DiskCovering.N27.Upper.Ranges.Block025
public import DiskCovering.N27.Upper.RangeData.Block026
meta import DiskCovering.N27.Upper.RangeData.Block026

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block026

def rows : Array IntervalCheckRow.Row := #[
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
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block026

theorem range3328 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3328 (u3328 z) :=
  Interval.mul (Block026.row_sound (0 : Fin 128)) (range3326 z hz) (range614 z hz)

theorem range3329 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3329 (u3329 z) :=
  Interval.neg (Block026.row_sound (1 : Fin 128)) (range3328 z hz)

theorem range3330 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3330 (u3330 z) :=
  Interval.add (Block026.row_sound (2 : Fin 128)) (range3327 z hz) (range3329 z hz)

theorem range3331 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3331 (u3331 z) :=
  Interval.add (Block026.row_sound (3 : Fin 128)) (range289 z hz) (range615 z hz)

theorem range3332 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3332 (u3332 z) :=
  Interval.mul (Block026.row_sound (4 : Fin 128)) (range3235 z hz) (range3326 z hz)

theorem range3333 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3333 (u3333 z) :=
  Interval.mul (Block026.row_sound (5 : Fin 128)) (range3331 z hz) (range3241 z hz)

theorem range3334 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3334 (u3334 z) :=
  Interval.neg (Block026.row_sound (6 : Fin 128)) (range3333 z hz)

theorem range3335 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3335 (u3335 z) :=
  Interval.add (Block026.row_sound (7 : Fin 128)) (range3332 z hz) (range3334 z hz)

theorem range3336 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3336 (u3336 z) :=
  Interval.add (Block026.row_sound (8 : Fin 128)) (range250 z hz) (range647 z hz)

theorem range3337 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3337 (u3337 z) :=
  Interval.add (Block026.row_sound (9 : Fin 128)) (range292 z hz) (range649 z hz)

theorem range3338 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3338 (u3338 z) :=
  Interval.mul (Block026.row_sound (10 : Fin 128)) (range3336 z hz) (range650 z hz)

theorem range3339 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3339 (u3339 z) :=
  Interval.mul (Block026.row_sound (11 : Fin 128)) (range3337 z hz) (range648 z hz)

theorem range3340 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3340 (u3340 z) :=
  Interval.neg (Block026.row_sound (12 : Fin 128)) (range3339 z hz)

theorem range3341 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3341 (u3341 z) :=
  Interval.add (Block026.row_sound (13 : Fin 128)) (range3338 z hz) (range3340 z hz)

theorem range3342 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3342 (u3342 z) :=
  Interval.add (Block026.row_sound (14 : Fin 128)) (range258 z hz) (range647 z hz)

theorem range3343 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3343 (u3343 z) :=
  Interval.add (Block026.row_sound (15 : Fin 128)) (range290 z hz) (range649 z hz)

theorem range3344 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3344 (u3344 z) :=
  Interval.mul (Block026.row_sound (16 : Fin 128)) (range3342 z hz) (range3337 z hz)

theorem range3345 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3345 (u3345 z) :=
  Interval.mul (Block026.row_sound (17 : Fin 128)) (range3343 z hz) (range3336 z hz)

theorem range3346 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3346 (u3346 z) :=
  Interval.neg (Block026.row_sound (18 : Fin 128)) (range3345 z hz)

theorem range3347 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3347 (u3347 z) :=
  Interval.add (Block026.row_sound (19 : Fin 128)) (range3344 z hz) (range3346 z hz)

theorem range3348 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3348 (u3348 z) :=
  Interval.mul (Block026.row_sound (20 : Fin 128)) (range3096 z hz) (range3197 z hz)

theorem range3349 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3349 (u3349 z) :=
  Interval.mul (Block026.row_sound (21 : Fin 128)) (range3097 z hz) (range3196 z hz)

theorem range3350 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3350 (u3350 z) :=
  Interval.neg (Block026.row_sound (22 : Fin 128)) (range3349 z hz)

theorem range3351 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3351 (u3351 z) :=
  Interval.add (Block026.row_sound (23 : Fin 128)) (range3348 z hz) (range3350 z hz)

theorem range3352 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3352 (u3352 z) :=
  Interval.add (Block026.row_sound (24 : Fin 128)) (range292 z hz) (range2188 z hz)

theorem range3353 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3353 (u3353 z) :=
  Interval.mul (Block026.row_sound (25 : Fin 128)) (range3212 z hz) (range3007 z hz)

theorem range3354 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3354 (u3354 z) :=
  Interval.mul (Block026.row_sound (26 : Fin 128)) (range3352 z hz) (range3006 z hz)

theorem range3355 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3355 (u3355 z) :=
  Interval.neg (Block026.row_sound (27 : Fin 128)) (range3354 z hz)

theorem range3356 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3356 (u3356 z) :=
  Interval.add (Block026.row_sound (28 : Fin 128)) (range3353 z hz) (range3355 z hz)

theorem range3357 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3357 (u3357 z) :=
  Interval.mul (Block026.row_sound (29 : Fin 128)) (range235 z hz) (range246 z hz)

theorem range3358 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3358 (u3358 z) :=
  Interval.mul (Block026.row_sound (30 : Fin 128)) (range238 z hz) (range242 z hz)

theorem range3359 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3359 (u3359 z) :=
  Interval.neg (Block026.row_sound (31 : Fin 128)) (range3358 z hz)

theorem range3360 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3360 (u3360 z) :=
  Interval.add (Block026.row_sound (32 : Fin 128)) (range3357 z hz) (range3359 z hz)

theorem range3361 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3361 (u3361 z) :=
  Interval.mul (Block026.row_sound (33 : Fin 128)) (range242 z hz) (range254 z hz)

theorem range3362 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3362 (u3362 z) :=
  Interval.mul (Block026.row_sound (34 : Fin 128)) (range246 z hz) (range250 z hz)

theorem range3363 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3363 (u3363 z) :=
  Interval.neg (Block026.row_sound (35 : Fin 128)) (range3362 z hz)

theorem range3364 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3364 (u3364 z) :=
  Interval.add (Block026.row_sound (36 : Fin 128)) (range3361 z hz) (range3363 z hz)

theorem range3365 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3365 (u3365 z) :=
  Interval.mul (Block026.row_sound (37 : Fin 128)) (range250 z hz) (range262 z hz)

theorem range3366 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3366 (u3366 z) :=
  Interval.mul (Block026.row_sound (38 : Fin 128)) (range254 z hz) (range258 z hz)

theorem range3367 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3367 (u3367 z) :=
  Interval.neg (Block026.row_sound (39 : Fin 128)) (range3366 z hz)

theorem range3368 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3368 (u3368 z) :=
  Interval.add (Block026.row_sound (40 : Fin 128)) (range3365 z hz) (range3367 z hz)

theorem range3369 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3369 (u3369 z) :=
  Interval.mul (Block026.row_sound (41 : Fin 128)) (range258 z hz) (range270 z hz)

theorem range3370 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3370 (u3370 z) :=
  Interval.mul (Block026.row_sound (42 : Fin 128)) (range262 z hz) (range266 z hz)

theorem range3371 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3371 (u3371 z) :=
  Interval.neg (Block026.row_sound (43 : Fin 128)) (range3370 z hz)

theorem range3372 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3372 (u3372 z) :=
  Interval.add (Block026.row_sound (44 : Fin 128)) (range3369 z hz) (range3371 z hz)

theorem range3373 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3373 (u3373 z) :=
  Interval.mul (Block026.row_sound (45 : Fin 128)) (range266 z hz) (range276 z hz)

theorem range3374 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3374 (u3374 z) :=
  Interval.mul (Block026.row_sound (46 : Fin 128)) (range270 z hz) (range273 z hz)

theorem range3375 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3375 (u3375 z) :=
  Interval.neg (Block026.row_sound (47 : Fin 128)) (range3374 z hz)

theorem range3376 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3376 (u3376 z) :=
  Interval.add (Block026.row_sound (48 : Fin 128)) (range3373 z hz) (range3375 z hz)

theorem range3377 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3377 (u3377 z) :=
  Interval.mul (Block026.row_sound (49 : Fin 128)) (range273 z hz) (range280 z hz)

theorem range3378 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3378 (u3378 z) :=
  Interval.mul (Block026.row_sound (50 : Fin 128)) (range276 z hz) (range278 z hz)

theorem range3379 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3379 (u3379 z) :=
  Interval.neg (Block026.row_sound (51 : Fin 128)) (range3378 z hz)

theorem range3380 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3380 (u3380 z) :=
  Interval.add (Block026.row_sound (52 : Fin 128)) (range3377 z hz) (range3379 z hz)

theorem range3381 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3381 (u3381 z) :=
  Interval.mul (Block026.row_sound (53 : Fin 128)) (range278 z hz) (range284 z hz)

theorem range3382 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3382 (u3382 z) :=
  Interval.mul (Block026.row_sound (54 : Fin 128)) (range280 z hz) (range282 z hz)

theorem range3383 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3383 (u3383 z) :=
  Interval.neg (Block026.row_sound (55 : Fin 128)) (range3382 z hz)

theorem range3384 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3384 (u3384 z) :=
  Interval.add (Block026.row_sound (56 : Fin 128)) (range3381 z hz) (range3383 z hz)

theorem range3385 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3385 (u3385 z) :=
  Interval.mul (Block026.row_sound (57 : Fin 128)) (range282 z hz) (range285 z hz)

theorem range3386 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3386 (u3386 z) :=
  Interval.mul (Block026.row_sound (58 : Fin 128)) (range284 z hz) (range282 z hz)

theorem range3387 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3387 (u3387 z) :=
  Interval.neg (Block026.row_sound (59 : Fin 128)) (range3386 z hz)

theorem range3388 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3388 (u3388 z) :=
  Interval.add (Block026.row_sound (60 : Fin 128)) (range3385 z hz) (range3387 z hz)

theorem range3389 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3389 (u3389 z) :=
  Interval.mul (Block026.row_sound (61 : Fin 128)) (range282 z hz) (range286 z hz)

theorem range3390 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3390 (u3390 z) :=
  Interval.mul (Block026.row_sound (62 : Fin 128)) (range285 z hz) (range278 z hz)

theorem range3391 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3391 (u3391 z) :=
  Interval.neg (Block026.row_sound (63 : Fin 128)) (range3390 z hz)

theorem range3392 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3392 (u3392 z) :=
  Interval.add (Block026.row_sound (64 : Fin 128)) (range3389 z hz) (range3391 z hz)

theorem range3393 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3393 (u3393 z) :=
  Interval.mul (Block026.row_sound (65 : Fin 128)) (range278 z hz) (range288 z hz)

theorem range3394 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3394 (u3394 z) :=
  Interval.mul (Block026.row_sound (66 : Fin 128)) (range286 z hz) (range287 z hz)

theorem range3395 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3395 (u3395 z) :=
  Interval.neg (Block026.row_sound (67 : Fin 128)) (range3394 z hz)

theorem range3396 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3396 (u3396 z) :=
  Interval.add (Block026.row_sound (68 : Fin 128)) (range3393 z hz) (range3395 z hz)

theorem range3397 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3397 (u3397 z) :=
  Interval.mul (Block026.row_sound (69 : Fin 128)) (range287 z hz) (range289 z hz)

theorem range3398 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3398 (u3398 z) :=
  Interval.mul (Block026.row_sound (70 : Fin 128)) (range288 z hz) (range266 z hz)

theorem range3399 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3399 (u3399 z) :=
  Interval.neg (Block026.row_sound (71 : Fin 128)) (range3398 z hz)

theorem range3400 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3400 (u3400 z) :=
  Interval.add (Block026.row_sound (72 : Fin 128)) (range3397 z hz) (range3399 z hz)

theorem range3401 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3401 (u3401 z) :=
  Interval.mul (Block026.row_sound (73 : Fin 128)) (range266 z hz) (range290 z hz)

theorem range3402 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3402 (u3402 z) :=
  Interval.mul (Block026.row_sound (74 : Fin 128)) (range289 z hz) (range258 z hz)

theorem range3403 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3403 (u3403 z) :=
  Interval.neg (Block026.row_sound (75 : Fin 128)) (range3402 z hz)

theorem range3404 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3404 (u3404 z) :=
  Interval.add (Block026.row_sound (76 : Fin 128)) (range3401 z hz) (range3403 z hz)

theorem range3405 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3405 (u3405 z) :=
  Interval.mul (Block026.row_sound (77 : Fin 128)) (range258 z hz) (range292 z hz)

theorem range3406 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3406 (u3406 z) :=
  Interval.mul (Block026.row_sound (78 : Fin 128)) (range290 z hz) (range250 z hz)

theorem range3407 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3407 (u3407 z) :=
  Interval.neg (Block026.row_sound (79 : Fin 128)) (range3406 z hz)

theorem range3408 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3408 (u3408 z) :=
  Interval.add (Block026.row_sound (80 : Fin 128)) (range3405 z hz) (range3407 z hz)

theorem range3409 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3409 (u3409 z) :=
  Interval.mul (Block026.row_sound (81 : Fin 128)) (range250 z hz) (range294 z hz)

theorem range3410 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3410 (u3410 z) :=
  Interval.mul (Block026.row_sound (82 : Fin 128)) (range292 z hz) (range242 z hz)

theorem range3411 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3411 (u3411 z) :=
  Interval.neg (Block026.row_sound (83 : Fin 128)) (range3410 z hz)

theorem range3412 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3412 (u3412 z) :=
  Interval.add (Block026.row_sound (84 : Fin 128)) (range3409 z hz) (range3411 z hz)

theorem range3413 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3413 (u3413 z) :=
  Interval.mul (Block026.row_sound (85 : Fin 128)) (range242 z hz) (range238 z hz)

theorem range3414 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3414 (u3414 z) :=
  Interval.mul (Block026.row_sound (86 : Fin 128)) (range294 z hz) (range235 z hz)

theorem range3415 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3415 (u3415 z) :=
  Interval.neg (Block026.row_sound (87 : Fin 128)) (range3414 z hz)

theorem range3416 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3416 (u3416 z) :=
  Interval.add (Block026.row_sound (88 : Fin 128)) (range3413 z hz) (range3415 z hz)

theorem range3417 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3417 (u3417 z) :=
  Interval.mul (Block026.row_sound (89 : Fin 128)) (range4 z hz) (range4 z hz)

theorem range3418 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3418 (u3418 z) :=
  Interval.add (Block026.row_sound (90 : Fin 128)) (range338 z hz) (range313 z hz)

theorem range3419 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3419 (u3419 z) :=
  Interval.add (Block026.row_sound (91 : Fin 128)) (range347 z hz) (range315 z hz)

theorem range3420 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3420 (u3420 z) :=
  Interval.mul (Block026.row_sound (92 : Fin 128)) (range3418 z hz) (range3418 z hz)

theorem range3421 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3421 (u3421 z) :=
  Interval.mul (Block026.row_sound (93 : Fin 128)) (range12 z hz) (range3419 z hz)

theorem range3422 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3422 (u3422 z) :=
  Interval.mul (Block026.row_sound (94 : Fin 128)) (range3421 z hz) (range3419 z hz)

theorem range3423 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3423 (u3423 z) :=
  Interval.add (Block026.row_sound (95 : Fin 128)) (range3420 z hz) (range3422 z hz)

theorem range3424 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3424 (u3424 z) :=
  Interval.neg (Block026.row_sound (96 : Fin 128)) (range3423 z hz)

theorem range3425 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3425 (u3425 z) :=
  Interval.add (Block026.row_sound (97 : Fin 128)) (range3417 z hz) (range3424 z hz)

theorem range3426 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3426 (u3426 z) :=
  Interval.add (Block026.row_sound (98 : Fin 128)) (range347 z hz) (range2991 z hz)

theorem range3427 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3427 (u3427 z) :=
  Interval.mul (Block026.row_sound (99 : Fin 128)) (range12 z hz) (range3426 z hz)

theorem range3428 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3428 (u3428 z) :=
  Interval.mul (Block026.row_sound (100 : Fin 128)) (range3427 z hz) (range3426 z hz)

theorem range3429 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3429 (u3429 z) :=
  Interval.add (Block026.row_sound (101 : Fin 128)) (range3420 z hz) (range3428 z hz)

theorem range3430 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3430 (u3430 z) :=
  Interval.neg (Block026.row_sound (102 : Fin 128)) (range3429 z hz)

theorem range3431 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3431 (u3431 z) :=
  Interval.add (Block026.row_sound (103 : Fin 128)) (range3417 z hz) (range3430 z hz)

theorem range3432 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3432 (u3432 z) :=
  Interval.add (Block026.row_sound (104 : Fin 128)) (range338 z hz) (range1880 z hz)

theorem range3433 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3433 (u3433 z) :=
  Interval.add (Block026.row_sound (105 : Fin 128)) (range347 z hz) (range1882 z hz)

theorem range3434 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3434 (u3434 z) :=
  Interval.mul (Block026.row_sound (106 : Fin 128)) (range3432 z hz) (range3432 z hz)

theorem range3435 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3435 (u3435 z) :=
  Interval.mul (Block026.row_sound (107 : Fin 128)) (range12 z hz) (range3433 z hz)

theorem range3436 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3436 (u3436 z) :=
  Interval.mul (Block026.row_sound (108 : Fin 128)) (range3435 z hz) (range3433 z hz)

theorem range3437 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3437 (u3437 z) :=
  Interval.add (Block026.row_sound (109 : Fin 128)) (range3434 z hz) (range3436 z hz)

theorem range3438 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3438 (u3438 z) :=
  Interval.neg (Block026.row_sound (110 : Fin 128)) (range3437 z hz)

theorem range3439 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3439 (u3439 z) :=
  Interval.add (Block026.row_sound (111 : Fin 128)) (range3417 z hz) (range3438 z hz)

theorem range3440 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3440 (u3440 z) :=
  Interval.add (Block026.row_sound (112 : Fin 128)) (range393 z hz) (range368 z hz)

theorem range3441 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3441 (u3441 z) :=
  Interval.add (Block026.row_sound (113 : Fin 128)) (range401 z hz) (range370 z hz)

theorem range3442 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3442 (u3442 z) :=
  Interval.mul (Block026.row_sound (114 : Fin 128)) (range3440 z hz) (range3440 z hz)

theorem range3443 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3443 (u3443 z) :=
  Interval.mul (Block026.row_sound (115 : Fin 128)) (range12 z hz) (range3441 z hz)

theorem range3444 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3444 (u3444 z) :=
  Interval.mul (Block026.row_sound (116 : Fin 128)) (range3443 z hz) (range3441 z hz)

theorem range3445 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3445 (u3445 z) :=
  Interval.add (Block026.row_sound (117 : Fin 128)) (range3442 z hz) (range3444 z hz)

theorem range3446 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3446 (u3446 z) :=
  Interval.neg (Block026.row_sound (118 : Fin 128)) (range3445 z hz)

theorem range3447 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3447 (u3447 z) :=
  Interval.add (Block026.row_sound (119 : Fin 128)) (range3417 z hz) (range3446 z hz)

theorem range3448 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3448 (u3448 z) :=
  Interval.add (Block026.row_sound (120 : Fin 128)) (range393 z hz) (range402 z hz)

theorem range3449 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3449 (u3449 z) :=
  Interval.add (Block026.row_sound (121 : Fin 128)) (range401 z hz) (range404 z hz)

theorem range3450 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3450 (u3450 z) :=
  Interval.mul (Block026.row_sound (122 : Fin 128)) (range3448 z hz) (range3448 z hz)

theorem range3451 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3451 (u3451 z) :=
  Interval.mul (Block026.row_sound (123 : Fin 128)) (range12 z hz) (range3449 z hz)

theorem range3452 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3452 (u3452 z) :=
  Interval.mul (Block026.row_sound (124 : Fin 128)) (range3451 z hz) (range3449 z hz)

theorem range3453 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3453 (u3453 z) :=
  Interval.add (Block026.row_sound (125 : Fin 128)) (range3450 z hz) (range3452 z hz)

theorem range3454 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3454 (u3454 z) :=
  Interval.neg (Block026.row_sound (126 : Fin 128)) (range3453 z hz)

theorem range3455 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3455 (u3455 z) :=
  Interval.add (Block026.row_sound (127 : Fin 128)) (range3417 z hz) (range3454 z hz)

end DiskCovering.N27.Upper.Circuit
