module

public import DiskCovering.N27.Upper.Ranges.Block017
meta import DiskCovering.N27.Upper.Ranges.Block017
public import DiskCovering.N27.Upper.RangeData.Block018
meta import DiskCovering.N27.Upper.RangeData.Block018

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block018

def rows : Array IntervalCheckRow.Row := #[
  .mul b2294 b2301 b2304,
  .neg b2304 b2305,
  .add b2303 b2305 b2306,
  .add b105 b1517 b2307,
  .add b120 b1519 b2308,
  .mul b2277 b2308 b2309,
  .mul b2278 b2307 b2310,
  .neg b2310 b2311,
  .add b2309 b2311 b2312,
  .add b105 b1001 b2313,
  .add b120 b1003 b2314,
  .mul b2287 b2314 b2315,
  .mul b2288 b2313 b2316,
  .neg b2316 b2317,
  .add b2315 b2317 b2318,
  .mul b1011 b2314 b2319,
  .mul b1012 b2313 b2320,
  .neg b2320 b2321,
  .add b2319 b2321 b2322,
  .add b105 b1021 b2323,
  .add b120 b1023 b2324,
  .mul b2224 b2324 b2325,
  .mul b2225 b2323 b2326,
  .neg b2326 b2327,
  .add b2325 b2327 b2328,
  .add b214 b613 b2329,
  .add b215 b615 b2330,
  .mul b2329 b2294 b2331,
  .mul b2330 b2293 b2332,
  .neg b2332 b2333,
  .add b2331 b2333 b2334,
  .mul b2329 b2302 b2335,
  .mul b2330 b2301 b2336,
  .neg b2336 b2337,
  .add b2335 b2337 b2338,
  .add b105 b1417 b2339,
  .add b120 b1419 b2340,
  .mul b1427 b2340 b2341,
  .mul b1428 b2339 b2342,
  .neg b2342 b2343,
  .add b2341 b2343 b2344,
  .mul b617 b2330 b2345,
  .mul b618 b2329 b2346,
  .neg b2346 b2347,
  .add b2345 b2347 b2348,
  .mul b617 b2302 b2349,
  .mul b618 b2301 b2350,
  .neg b2350 b2351,
  .add b2349 b2351 b2352,
  .add b105 b1304 b2353,
  .add b120 b1306 b2354,
  .mul b1314 b2354 b2355,
  .mul b1315 b2353 b2356,
  .neg b2356 b2357,
  .add b2355 b2357 b2358,
  .add b278 b1517 b2359,
  .add b286 b1519 b2360,
  .mul b2359 b2278 b2361,
  .mul b2360 b2277 b2362,
  .neg b2362 b2363,
  .add b2361 b2363 b2364,
  .add b113 b1517 b2365,
  .add b114 b1519 b2366,
  .mul b2359 b2366 b2367,
  .mul b2360 b2365 b2368,
  .neg b2368 b2369,
  .add b2367 b2369 b2370,
  .add b113 b981 b2371,
  .add b114 b983 b2372,
  .mul b991 b2372 b2373,
  .mul b992 b2371 b2374,
  .neg b2374 b2375,
  .add b2373 b2375 b2376,
  .add b113 b1001 b2377,
  .add b114 b1003 b2378,
  .mul b1471 b2378 b2379,
  .mul b1472 b2377 b2380,
  .neg b2380 b2381,
  .add b2379 b2381 b2382,
  .mul b2313 b1472 b2383,
  .mul b2314 b1471 b2384,
  .neg b2384 b2385,
  .add b2383 b2385 b2386,
  .mul b2313 b2378 b2387,
  .mul b2314 b2377 b2388,
  .neg b2388 b2389,
  .add b2387 b2389 b2390,
  .add b195 b450 b2391,
  .neg b120 b2392,
  .add b196 b2392 b2393,
  .add b114 b2392 b2394,
  .mul b2391 b2394 b2395,
  .mul b2393 b451 b2396,
  .neg b2396 b2397,
  .add b2395 b2397 b2398,
  .add b214 b450 b2399,
  .add b215 b2392 b2400,
  .mul b2399 b2393 b2401,
  .mul b2400 b2391 b2402,
  .neg b2402 b2403,
  .add b2401 b2403 b2404,
  .mul b2399 b2394 b2405,
  .mul b2400 b451 b2406,
  .neg b2406 b2407,
  .add b2405 b2407 b2408,
  .add b113 b1417 b2409,
  .add b114 b1419 b2410,
  .mul b1427 b2410 b2411,
  .mul b1428 b2409 b2412,
  .neg b2412 b2413,
  .add b2411 b2413 b2414,
  .add b282 b1517 b2415,
  .add b285 b1519 b2416,
  .mul b2415 b2360 b2417,
  .mul b2416 b2359 b2418,
  .neg b2418 b2419,
  .add b2417 b2419 b2420,
  .add b132 b1517 b2421,
  .add b144 b1519 b2422,
  .mul b2415 b2422 b2423,
  .mul b2416 b2421 b2424,
  .neg b2424 b2425,
  .add b2423 b2425 b2426,
  .add b132 b945 b2427,
  .add b144 b965 b2428,
  .mul b955 b2428 b2429,
  .mul b972 b2427 b2430,
  .neg b2430 b2431]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block018

theorem range2304 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2304 (u2304 z) :=
  Interval.mul (Block018.row_sound (0 : Fin 128)) (range2294 z hz) (range2301 z hz)

theorem range2305 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2305 (u2305 z) :=
  Interval.neg (Block018.row_sound (1 : Fin 128)) (range2304 z hz)

theorem range2306 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2306 (u2306 z) :=
  Interval.add (Block018.row_sound (2 : Fin 128)) (range2303 z hz) (range2305 z hz)

theorem range2307 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2307 (u2307 z) :=
  Interval.add (Block018.row_sound (3 : Fin 128)) (range105 z hz) (range1517 z hz)

theorem range2308 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2308 (u2308 z) :=
  Interval.add (Block018.row_sound (4 : Fin 128)) (range120 z hz) (range1519 z hz)

theorem range2309 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2309 (u2309 z) :=
  Interval.mul (Block018.row_sound (5 : Fin 128)) (range2277 z hz) (range2308 z hz)

theorem range2310 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2310 (u2310 z) :=
  Interval.mul (Block018.row_sound (6 : Fin 128)) (range2278 z hz) (range2307 z hz)

theorem range2311 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2311 (u2311 z) :=
  Interval.neg (Block018.row_sound (7 : Fin 128)) (range2310 z hz)

theorem range2312 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2312 (u2312 z) :=
  Interval.add (Block018.row_sound (8 : Fin 128)) (range2309 z hz) (range2311 z hz)

theorem range2313 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2313 (u2313 z) :=
  Interval.add (Block018.row_sound (9 : Fin 128)) (range105 z hz) (range1001 z hz)

theorem range2314 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2314 (u2314 z) :=
  Interval.add (Block018.row_sound (10 : Fin 128)) (range120 z hz) (range1003 z hz)

theorem range2315 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2315 (u2315 z) :=
  Interval.mul (Block018.row_sound (11 : Fin 128)) (range2287 z hz) (range2314 z hz)

theorem range2316 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2316 (u2316 z) :=
  Interval.mul (Block018.row_sound (12 : Fin 128)) (range2288 z hz) (range2313 z hz)

theorem range2317 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2317 (u2317 z) :=
  Interval.neg (Block018.row_sound (13 : Fin 128)) (range2316 z hz)

theorem range2318 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2318 (u2318 z) :=
  Interval.add (Block018.row_sound (14 : Fin 128)) (range2315 z hz) (range2317 z hz)

theorem range2319 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2319 (u2319 z) :=
  Interval.mul (Block018.row_sound (15 : Fin 128)) (range1011 z hz) (range2314 z hz)

theorem range2320 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2320 (u2320 z) :=
  Interval.mul (Block018.row_sound (16 : Fin 128)) (range1012 z hz) (range2313 z hz)

theorem range2321 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2321 (u2321 z) :=
  Interval.neg (Block018.row_sound (17 : Fin 128)) (range2320 z hz)

theorem range2322 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2322 (u2322 z) :=
  Interval.add (Block018.row_sound (18 : Fin 128)) (range2319 z hz) (range2321 z hz)

theorem range2323 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2323 (u2323 z) :=
  Interval.add (Block018.row_sound (19 : Fin 128)) (range105 z hz) (range1021 z hz)

theorem range2324 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2324 (u2324 z) :=
  Interval.add (Block018.row_sound (20 : Fin 128)) (range120 z hz) (range1023 z hz)

theorem range2325 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2325 (u2325 z) :=
  Interval.mul (Block018.row_sound (21 : Fin 128)) (range2224 z hz) (range2324 z hz)

theorem range2326 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2326 (u2326 z) :=
  Interval.mul (Block018.row_sound (22 : Fin 128)) (range2225 z hz) (range2323 z hz)

theorem range2327 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2327 (u2327 z) :=
  Interval.neg (Block018.row_sound (23 : Fin 128)) (range2326 z hz)

theorem range2328 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2328 (u2328 z) :=
  Interval.add (Block018.row_sound (24 : Fin 128)) (range2325 z hz) (range2327 z hz)

theorem range2329 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2329 (u2329 z) :=
  Interval.add (Block018.row_sound (25 : Fin 128)) (range214 z hz) (range613 z hz)

theorem range2330 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2330 (u2330 z) :=
  Interval.add (Block018.row_sound (26 : Fin 128)) (range215 z hz) (range615 z hz)

theorem range2331 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2331 (u2331 z) :=
  Interval.mul (Block018.row_sound (27 : Fin 128)) (range2329 z hz) (range2294 z hz)

theorem range2332 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2332 (u2332 z) :=
  Interval.mul (Block018.row_sound (28 : Fin 128)) (range2330 z hz) (range2293 z hz)

theorem range2333 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2333 (u2333 z) :=
  Interval.neg (Block018.row_sound (29 : Fin 128)) (range2332 z hz)

theorem range2334 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2334 (u2334 z) :=
  Interval.add (Block018.row_sound (30 : Fin 128)) (range2331 z hz) (range2333 z hz)

theorem range2335 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2335 (u2335 z) :=
  Interval.mul (Block018.row_sound (31 : Fin 128)) (range2329 z hz) (range2302 z hz)

theorem range2336 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2336 (u2336 z) :=
  Interval.mul (Block018.row_sound (32 : Fin 128)) (range2330 z hz) (range2301 z hz)

theorem range2337 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2337 (u2337 z) :=
  Interval.neg (Block018.row_sound (33 : Fin 128)) (range2336 z hz)

theorem range2338 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2338 (u2338 z) :=
  Interval.add (Block018.row_sound (34 : Fin 128)) (range2335 z hz) (range2337 z hz)

theorem range2339 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2339 (u2339 z) :=
  Interval.add (Block018.row_sound (35 : Fin 128)) (range105 z hz) (range1417 z hz)

theorem range2340 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2340 (u2340 z) :=
  Interval.add (Block018.row_sound (36 : Fin 128)) (range120 z hz) (range1419 z hz)

theorem range2341 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2341 (u2341 z) :=
  Interval.mul (Block018.row_sound (37 : Fin 128)) (range1427 z hz) (range2340 z hz)

theorem range2342 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2342 (u2342 z) :=
  Interval.mul (Block018.row_sound (38 : Fin 128)) (range1428 z hz) (range2339 z hz)

theorem range2343 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2343 (u2343 z) :=
  Interval.neg (Block018.row_sound (39 : Fin 128)) (range2342 z hz)

theorem range2344 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2344 (u2344 z) :=
  Interval.add (Block018.row_sound (40 : Fin 128)) (range2341 z hz) (range2343 z hz)

theorem range2345 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2345 (u2345 z) :=
  Interval.mul (Block018.row_sound (41 : Fin 128)) (range617 z hz) (range2330 z hz)

theorem range2346 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2346 (u2346 z) :=
  Interval.mul (Block018.row_sound (42 : Fin 128)) (range618 z hz) (range2329 z hz)

theorem range2347 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2347 (u2347 z) :=
  Interval.neg (Block018.row_sound (43 : Fin 128)) (range2346 z hz)

theorem range2348 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2348 (u2348 z) :=
  Interval.add (Block018.row_sound (44 : Fin 128)) (range2345 z hz) (range2347 z hz)

theorem range2349 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2349 (u2349 z) :=
  Interval.mul (Block018.row_sound (45 : Fin 128)) (range617 z hz) (range2302 z hz)

theorem range2350 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2350 (u2350 z) :=
  Interval.mul (Block018.row_sound (46 : Fin 128)) (range618 z hz) (range2301 z hz)

theorem range2351 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2351 (u2351 z) :=
  Interval.neg (Block018.row_sound (47 : Fin 128)) (range2350 z hz)

theorem range2352 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2352 (u2352 z) :=
  Interval.add (Block018.row_sound (48 : Fin 128)) (range2349 z hz) (range2351 z hz)

theorem range2353 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2353 (u2353 z) :=
  Interval.add (Block018.row_sound (49 : Fin 128)) (range105 z hz) (range1304 z hz)

theorem range2354 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2354 (u2354 z) :=
  Interval.add (Block018.row_sound (50 : Fin 128)) (range120 z hz) (range1306 z hz)

theorem range2355 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2355 (u2355 z) :=
  Interval.mul (Block018.row_sound (51 : Fin 128)) (range1314 z hz) (range2354 z hz)

theorem range2356 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2356 (u2356 z) :=
  Interval.mul (Block018.row_sound (52 : Fin 128)) (range1315 z hz) (range2353 z hz)

theorem range2357 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2357 (u2357 z) :=
  Interval.neg (Block018.row_sound (53 : Fin 128)) (range2356 z hz)

theorem range2358 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2358 (u2358 z) :=
  Interval.add (Block018.row_sound (54 : Fin 128)) (range2355 z hz) (range2357 z hz)

theorem range2359 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2359 (u2359 z) :=
  Interval.add (Block018.row_sound (55 : Fin 128)) (range278 z hz) (range1517 z hz)

theorem range2360 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2360 (u2360 z) :=
  Interval.add (Block018.row_sound (56 : Fin 128)) (range286 z hz) (range1519 z hz)

theorem range2361 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2361 (u2361 z) :=
  Interval.mul (Block018.row_sound (57 : Fin 128)) (range2359 z hz) (range2278 z hz)

theorem range2362 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2362 (u2362 z) :=
  Interval.mul (Block018.row_sound (58 : Fin 128)) (range2360 z hz) (range2277 z hz)

theorem range2363 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2363 (u2363 z) :=
  Interval.neg (Block018.row_sound (59 : Fin 128)) (range2362 z hz)

theorem range2364 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2364 (u2364 z) :=
  Interval.add (Block018.row_sound (60 : Fin 128)) (range2361 z hz) (range2363 z hz)

theorem range2365 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2365 (u2365 z) :=
  Interval.add (Block018.row_sound (61 : Fin 128)) (range113 z hz) (range1517 z hz)

theorem range2366 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2366 (u2366 z) :=
  Interval.add (Block018.row_sound (62 : Fin 128)) (range114 z hz) (range1519 z hz)

theorem range2367 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2367 (u2367 z) :=
  Interval.mul (Block018.row_sound (63 : Fin 128)) (range2359 z hz) (range2366 z hz)

theorem range2368 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2368 (u2368 z) :=
  Interval.mul (Block018.row_sound (64 : Fin 128)) (range2360 z hz) (range2365 z hz)

theorem range2369 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2369 (u2369 z) :=
  Interval.neg (Block018.row_sound (65 : Fin 128)) (range2368 z hz)

theorem range2370 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2370 (u2370 z) :=
  Interval.add (Block018.row_sound (66 : Fin 128)) (range2367 z hz) (range2369 z hz)

theorem range2371 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2371 (u2371 z) :=
  Interval.add (Block018.row_sound (67 : Fin 128)) (range113 z hz) (range981 z hz)

theorem range2372 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2372 (u2372 z) :=
  Interval.add (Block018.row_sound (68 : Fin 128)) (range114 z hz) (range983 z hz)

theorem range2373 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2373 (u2373 z) :=
  Interval.mul (Block018.row_sound (69 : Fin 128)) (range991 z hz) (range2372 z hz)

theorem range2374 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2374 (u2374 z) :=
  Interval.mul (Block018.row_sound (70 : Fin 128)) (range992 z hz) (range2371 z hz)

theorem range2375 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2375 (u2375 z) :=
  Interval.neg (Block018.row_sound (71 : Fin 128)) (range2374 z hz)

theorem range2376 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2376 (u2376 z) :=
  Interval.add (Block018.row_sound (72 : Fin 128)) (range2373 z hz) (range2375 z hz)

theorem range2377 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2377 (u2377 z) :=
  Interval.add (Block018.row_sound (73 : Fin 128)) (range113 z hz) (range1001 z hz)

theorem range2378 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2378 (u2378 z) :=
  Interval.add (Block018.row_sound (74 : Fin 128)) (range114 z hz) (range1003 z hz)

theorem range2379 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2379 (u2379 z) :=
  Interval.mul (Block018.row_sound (75 : Fin 128)) (range1471 z hz) (range2378 z hz)

theorem range2380 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2380 (u2380 z) :=
  Interval.mul (Block018.row_sound (76 : Fin 128)) (range1472 z hz) (range2377 z hz)

theorem range2381 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2381 (u2381 z) :=
  Interval.neg (Block018.row_sound (77 : Fin 128)) (range2380 z hz)

theorem range2382 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2382 (u2382 z) :=
  Interval.add (Block018.row_sound (78 : Fin 128)) (range2379 z hz) (range2381 z hz)

theorem range2383 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2383 (u2383 z) :=
  Interval.mul (Block018.row_sound (79 : Fin 128)) (range2313 z hz) (range1472 z hz)

theorem range2384 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2384 (u2384 z) :=
  Interval.mul (Block018.row_sound (80 : Fin 128)) (range2314 z hz) (range1471 z hz)

theorem range2385 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2385 (u2385 z) :=
  Interval.neg (Block018.row_sound (81 : Fin 128)) (range2384 z hz)

theorem range2386 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2386 (u2386 z) :=
  Interval.add (Block018.row_sound (82 : Fin 128)) (range2383 z hz) (range2385 z hz)

theorem range2387 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2387 (u2387 z) :=
  Interval.mul (Block018.row_sound (83 : Fin 128)) (range2313 z hz) (range2378 z hz)

theorem range2388 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2388 (u2388 z) :=
  Interval.mul (Block018.row_sound (84 : Fin 128)) (range2314 z hz) (range2377 z hz)

theorem range2389 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2389 (u2389 z) :=
  Interval.neg (Block018.row_sound (85 : Fin 128)) (range2388 z hz)

theorem range2390 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2390 (u2390 z) :=
  Interval.add (Block018.row_sound (86 : Fin 128)) (range2387 z hz) (range2389 z hz)

theorem range2391 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2391 (u2391 z) :=
  Interval.add (Block018.row_sound (87 : Fin 128)) (range195 z hz) (range450 z hz)

theorem range2392 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2392 (u2392 z) :=
  Interval.neg (Block018.row_sound (88 : Fin 128)) (range120 z hz)

theorem range2393 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2393 (u2393 z) :=
  Interval.add (Block018.row_sound (89 : Fin 128)) (range196 z hz) (range2392 z hz)

theorem range2394 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2394 (u2394 z) :=
  Interval.add (Block018.row_sound (90 : Fin 128)) (range114 z hz) (range2392 z hz)

theorem range2395 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2395 (u2395 z) :=
  Interval.mul (Block018.row_sound (91 : Fin 128)) (range2391 z hz) (range2394 z hz)

theorem range2396 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2396 (u2396 z) :=
  Interval.mul (Block018.row_sound (92 : Fin 128)) (range2393 z hz) (range451 z hz)

theorem range2397 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2397 (u2397 z) :=
  Interval.neg (Block018.row_sound (93 : Fin 128)) (range2396 z hz)

theorem range2398 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2398 (u2398 z) :=
  Interval.add (Block018.row_sound (94 : Fin 128)) (range2395 z hz) (range2397 z hz)

theorem range2399 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2399 (u2399 z) :=
  Interval.add (Block018.row_sound (95 : Fin 128)) (range214 z hz) (range450 z hz)

theorem range2400 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2400 (u2400 z) :=
  Interval.add (Block018.row_sound (96 : Fin 128)) (range215 z hz) (range2392 z hz)

theorem range2401 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2401 (u2401 z) :=
  Interval.mul (Block018.row_sound (97 : Fin 128)) (range2399 z hz) (range2393 z hz)

theorem range2402 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2402 (u2402 z) :=
  Interval.mul (Block018.row_sound (98 : Fin 128)) (range2400 z hz) (range2391 z hz)

theorem range2403 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2403 (u2403 z) :=
  Interval.neg (Block018.row_sound (99 : Fin 128)) (range2402 z hz)

theorem range2404 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2404 (u2404 z) :=
  Interval.add (Block018.row_sound (100 : Fin 128)) (range2401 z hz) (range2403 z hz)

theorem range2405 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2405 (u2405 z) :=
  Interval.mul (Block018.row_sound (101 : Fin 128)) (range2399 z hz) (range2394 z hz)

theorem range2406 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2406 (u2406 z) :=
  Interval.mul (Block018.row_sound (102 : Fin 128)) (range2400 z hz) (range451 z hz)

theorem range2407 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2407 (u2407 z) :=
  Interval.neg (Block018.row_sound (103 : Fin 128)) (range2406 z hz)

theorem range2408 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2408 (u2408 z) :=
  Interval.add (Block018.row_sound (104 : Fin 128)) (range2405 z hz) (range2407 z hz)

theorem range2409 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2409 (u2409 z) :=
  Interval.add (Block018.row_sound (105 : Fin 128)) (range113 z hz) (range1417 z hz)

theorem range2410 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2410 (u2410 z) :=
  Interval.add (Block018.row_sound (106 : Fin 128)) (range114 z hz) (range1419 z hz)

theorem range2411 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2411 (u2411 z) :=
  Interval.mul (Block018.row_sound (107 : Fin 128)) (range1427 z hz) (range2410 z hz)

theorem range2412 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2412 (u2412 z) :=
  Interval.mul (Block018.row_sound (108 : Fin 128)) (range1428 z hz) (range2409 z hz)

theorem range2413 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2413 (u2413 z) :=
  Interval.neg (Block018.row_sound (109 : Fin 128)) (range2412 z hz)

theorem range2414 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2414 (u2414 z) :=
  Interval.add (Block018.row_sound (110 : Fin 128)) (range2411 z hz) (range2413 z hz)

theorem range2415 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2415 (u2415 z) :=
  Interval.add (Block018.row_sound (111 : Fin 128)) (range282 z hz) (range1517 z hz)

theorem range2416 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2416 (u2416 z) :=
  Interval.add (Block018.row_sound (112 : Fin 128)) (range285 z hz) (range1519 z hz)

theorem range2417 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2417 (u2417 z) :=
  Interval.mul (Block018.row_sound (113 : Fin 128)) (range2415 z hz) (range2360 z hz)

theorem range2418 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2418 (u2418 z) :=
  Interval.mul (Block018.row_sound (114 : Fin 128)) (range2416 z hz) (range2359 z hz)

theorem range2419 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2419 (u2419 z) :=
  Interval.neg (Block018.row_sound (115 : Fin 128)) (range2418 z hz)

theorem range2420 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2420 (u2420 z) :=
  Interval.add (Block018.row_sound (116 : Fin 128)) (range2417 z hz) (range2419 z hz)

theorem range2421 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2421 (u2421 z) :=
  Interval.add (Block018.row_sound (117 : Fin 128)) (range132 z hz) (range1517 z hz)

theorem range2422 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2422 (u2422 z) :=
  Interval.add (Block018.row_sound (118 : Fin 128)) (range144 z hz) (range1519 z hz)

theorem range2423 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2423 (u2423 z) :=
  Interval.mul (Block018.row_sound (119 : Fin 128)) (range2415 z hz) (range2422 z hz)

theorem range2424 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2424 (u2424 z) :=
  Interval.mul (Block018.row_sound (120 : Fin 128)) (range2416 z hz) (range2421 z hz)

theorem range2425 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2425 (u2425 z) :=
  Interval.neg (Block018.row_sound (121 : Fin 128)) (range2424 z hz)

theorem range2426 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2426 (u2426 z) :=
  Interval.add (Block018.row_sound (122 : Fin 128)) (range2423 z hz) (range2425 z hz)

theorem range2427 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2427 (u2427 z) :=
  Interval.add (Block018.row_sound (123 : Fin 128)) (range132 z hz) (range945 z hz)

theorem range2428 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2428 (u2428 z) :=
  Interval.add (Block018.row_sound (124 : Fin 128)) (range144 z hz) (range965 z hz)

theorem range2429 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2429 (u2429 z) :=
  Interval.mul (Block018.row_sound (125 : Fin 128)) (range955 z hz) (range2428 z hz)

theorem range2430 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2430 (u2430 z) :=
  Interval.mul (Block018.row_sound (126 : Fin 128)) (range972 z hz) (range2427 z hz)

theorem range2431 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2431 (u2431 z) :=
  Interval.neg (Block018.row_sound (127 : Fin 128)) (range2430 z hz)

end DiskCovering.N27.Upper.Circuit
