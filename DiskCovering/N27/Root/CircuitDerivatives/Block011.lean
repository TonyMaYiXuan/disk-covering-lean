module

public import DiskCovering.N27.Root.CircuitDerivatives.Block010

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace DiskCovering.N27.Root.Circuit

theorem drv5099_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (0 : Fin 8) t))
      (n6332 z) (z 0) :=
  update_mul_at z 0 n5064 n77 (n147 z) (n244 z)
    (drv5064_0 z hz) (drv77_0 z hz)

theorem drv5099_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (1 : Fin 8) t))
      (n6358 z) (z 1) :=
  update_mul_at z 1 n5064 n77 (n147 z) (n489 z)
    (drv5064_1 z hz) (drv77_1 z hz)

theorem drv5099_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (2 : Fin 8) t))
      (n6384 z) (z 2) :=
  update_mul_at z 2 n5064 n77 (n147 z) (n618 z)
    (drv5064_2 z hz) (drv77_2 z hz)

theorem drv5099_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (3 : Fin 8) t))
      (n6410 z) (z 3) :=
  update_mul_at z 3 n5064 n77 (n147 z) (n716 z)
    (drv5064_3 z hz) (drv77_3 z hz)

theorem drv5099_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (4 : Fin 8) t))
      (n6410 z) (z 4) :=
  update_mul_at z 4 n5064 n77 (n147 z) (n716 z)
    (drv5064_4 z hz) (drv77_4 z hz)

theorem drv5099_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (5 : Fin 8) t))
      (n6410 z) (z 5) :=
  update_mul_at z 5 n5064 n77 (n147 z) (n716 z)
    (drv5064_5 z hz) (drv77_5 z hz)

theorem drv5099_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (6 : Fin 8) t))
      (n6410 z) (z 6) :=
  update_mul_at z 6 n5064 n77 (n147 z) (n716 z)
    (drv5064_6 z hz) (drv77_6 z hz)

theorem drv5099_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (7 : Fin 8) t))
      (n6410 z) (z 7) :=
  update_mul_at z 7 n5064 n77 (n147 z) (n716 z)
    (drv5064_7 z hz) (drv77_7 z hz)

theorem drv5100_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (0 : Fin 8) t))
      (n6333 z) (z 0) :=
  (drv147_0 z hz).add (drv5099_0 z hz)

theorem drv5100_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (1 : Fin 8) t))
      (n6359 z) (z 1) :=
  (drv147_1 z hz).add (drv5099_1 z hz)

theorem drv5100_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (2 : Fin 8) t))
      (n6385 z) (z 2) :=
  (drv147_2 z hz).add (drv5099_2 z hz)

theorem drv5100_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (3 : Fin 8) t))
      (n6411 z) (z 3) :=
  (drv147_3 z hz).add (drv5099_3 z hz)

theorem drv5100_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (4 : Fin 8) t))
      (n6411 z) (z 4) :=
  (drv147_4 z hz).add (drv5099_4 z hz)

theorem drv5100_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (5 : Fin 8) t))
      (n6411 z) (z 5) :=
  (drv147_5 z hz).add (drv5099_5 z hz)

theorem drv5100_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (6 : Fin 8) t))
      (n6411 z) (z 6) :=
  (drv147_6 z hz).add (drv5099_6 z hz)

theorem drv5100_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (7 : Fin 8) t))
      (n6411 z) (z 7) :=
  (drv147_7 z hz).add (drv5099_7 z hz)

theorem drv5101_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (0 : Fin 8) t))
      (n6335 z) (z 0) :=
  update_mul_at z 0 n5084 n95 (n147 z) (n304 z)
    (drv5084_0 z hz) (drv95_0 z hz)

theorem drv5101_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (1 : Fin 8) t))
      (n6361 z) (z 1) :=
  update_mul_at z 1 n5084 n95 (n147 z) (n511 z)
    (drv5084_1 z hz) (drv95_1 z hz)

theorem drv5101_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (2 : Fin 8) t))
      (n6387 z) (z 2) :=
  update_mul_at z 2 n5084 n95 (n147 z) (n647 z)
    (drv5084_2 z hz) (drv95_2 z hz)

theorem drv5101_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (3 : Fin 8) t))
      (n6413 z) (z 3) :=
  update_mul_at z 3 n5084 n95 (n147 z) (n753 z)
    (drv5084_3 z hz) (drv95_3 z hz)

theorem drv5101_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (4 : Fin 8) t))
      (n6436 z) (z 4) :=
  update_mul_at z 4 n5084 n95 (n147 z) (n839 z)
    (drv5084_4 z hz) (drv95_4 z hz)

theorem drv5101_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (5 : Fin 8) t))
      (n6361 z) (z 5) :=
  update_mul_at z 5 n5084 n95 (n147 z) (n511 z)
    (drv5084_5 z hz) (drv95_5 z hz)

theorem drv5101_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (6 : Fin 8) t))
      (n6361 z) (z 6) :=
  update_mul_at z 6 n5084 n95 (n147 z) (n511 z)
    (drv5084_6 z hz) (drv95_6 z hz)

theorem drv5101_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (7 : Fin 8) t))
      (n6361 z) (z 7) :=
  update_mul_at z 7 n5084 n95 (n147 z) (n511 z)
    (drv5084_7 z hz) (drv95_7 z hz)

theorem drv5102_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (0 : Fin 8) t))
      (n6336 z) (z 0) :=
  (drv5100_0 z hz).add (drv5101_0 z hz)

theorem drv5102_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (1 : Fin 8) t))
      (n6362 z) (z 1) :=
  (drv5100_1 z hz).add (drv5101_1 z hz)

theorem drv5102_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (2 : Fin 8) t))
      (n6388 z) (z 2) :=
  (drv5100_2 z hz).add (drv5101_2 z hz)

theorem drv5102_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (3 : Fin 8) t))
      (n6414 z) (z 3) :=
  (drv5100_3 z hz).add (drv5101_3 z hz)

theorem drv5102_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (4 : Fin 8) t))
      (n6437 z) (z 4) :=
  (drv5100_4 z hz).add (drv5101_4 z hz)

theorem drv5102_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (5 : Fin 8) t))
      (n6458 z) (z 5) :=
  (drv5100_5 z hz).add (drv5101_5 z hz)

theorem drv5102_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (6 : Fin 8) t))
      (n6458 z) (z 6) :=
  (drv5100_6 z hz).add (drv5101_6 z hz)

theorem drv5102_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (7 : Fin 8) t))
      (n6458 z) (z 7) :=
  (drv5100_7 z hz).add (drv5101_7 z hz)

theorem drv5103_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5103_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5103_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5103_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5103_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5103_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5103_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5103_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5104_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (0 : Fin 8) t))
      (n6338 z) (z 0) :=
  update_mul_at z 0 n5103 n146 (n147 z) (n418 z)
    (drv5103_0 z hz) (drv146_0 z hz)

theorem drv5104_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (1 : Fin 8) t))
      (n6364 z) (z 1) :=
  update_mul_at z 1 n5103 n146 (n147 z) (n572 z)
    (drv5103_1 z hz) (drv146_1 z hz)

theorem drv5104_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (2 : Fin 8) t))
      (n6390 z) (z 2) :=
  update_mul_at z 2 n5103 n146 (n147 z) (n708 z)
    (drv5103_2 z hz) (drv146_2 z hz)

theorem drv5104_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (3 : Fin 8) t))
      (n6416 z) (z 3) :=
  update_mul_at z 3 n5103 n146 (n147 z) (n826 z)
    (drv5103_3 z hz) (drv146_3 z hz)

theorem drv5104_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (4 : Fin 8) t))
      (n6439 z) (z 4) :=
  update_mul_at z 4 n5103 n146 (n147 z) (n900 z)
    (drv5103_4 z hz) (drv146_4 z hz)

theorem drv5104_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (5 : Fin 8) t))
      (n6460 z) (z 5) :=
  update_mul_at z 5 n5103 n146 (n147 z) (n917 z)
    (drv5103_5 z hz) (drv146_5 z hz)

theorem drv5104_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (6 : Fin 8) t))
      (n6460 z) (z 6) :=
  update_mul_at z 6 n5103 n146 (n147 z) (n917 z)
    (drv5103_6 z hz) (drv146_6 z hz)

theorem drv5104_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (7 : Fin 8) t))
      (n6460 z) (z 7) :=
  update_mul_at z 7 n5103 n146 (n147 z) (n917 z)
    (drv5103_7 z hz) (drv146_7 z hz)

theorem drv5105_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (0 : Fin 8) t))
      (n6339 z) (z 0) :=
  (drv5102_0 z hz).add (drv5104_0 z hz)

theorem drv5105_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (1 : Fin 8) t))
      (n6365 z) (z 1) :=
  (drv5102_1 z hz).add (drv5104_1 z hz)

theorem drv5105_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (2 : Fin 8) t))
      (n6391 z) (z 2) :=
  (drv5102_2 z hz).add (drv5104_2 z hz)

theorem drv5105_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (3 : Fin 8) t))
      (n6417 z) (z 3) :=
  (drv5102_3 z hz).add (drv5104_3 z hz)

theorem drv5105_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (4 : Fin 8) t))
      (n6440 z) (z 4) :=
  (drv5102_4 z hz).add (drv5104_4 z hz)

theorem drv5105_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (5 : Fin 8) t))
      (n6461 z) (z 5) :=
  (drv5102_5 z hz).add (drv5104_5 z hz)

theorem drv5105_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (6 : Fin 8) t))
      (n6461 z) (z 6) :=
  (drv5102_6 z hz).add (drv5104_6 z hz)

theorem drv5105_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (7 : Fin 8) t))
      (n6461 z) (z 7) :=
  (drv5102_7 z hz).add (drv5104_7 z hz)

theorem drv5106_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (0 : Fin 8) t))
      (n6341 z) (z 0) :=
  update_mul_at z 0 n4953 n421 (n147 z) (n1369 z)
    (drv4953_0 z hz) (drv421_0 z hz)

theorem drv5106_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (1 : Fin 8) t))
      (n6367 z) (z 1) :=
  update_mul_at z 1 n4953 n421 (n147 z) (n1650 z)
    (drv4953_1 z hz) (drv421_1 z hz)

theorem drv5106_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (2 : Fin 8) t))
      (n6393 z) (z 2) :=
  update_mul_at z 2 n4953 n421 (n147 z) (n1907 z)
    (drv4953_2 z hz) (drv421_2 z hz)

theorem drv5106_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (3 : Fin 8) t))
      (n6419 z) (z 3) :=
  update_mul_at z 3 n4953 n421 (n147 z) (n2134 z)
    (drv4953_3 z hz) (drv421_3 z hz)

theorem drv5106_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (4 : Fin 8) t))
      (n6442 z) (z 4) :=
  update_mul_at z 4 n4953 n421 (n147 z) (n2275 z)
    (drv4953_4 z hz) (drv421_4 z hz)

theorem drv5106_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (5 : Fin 8) t))
      (n6463 z) (z 5) :=
  update_mul_at z 5 n4953 n421 (n147 z) (n2312 z)
    (drv4953_5 z hz) (drv421_5 z hz)

theorem drv5106_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (6 : Fin 8) t))
      (n6480 z) (z 6) :=
  update_mul_at z 6 n4953 n421 (n147 z) (n2317 z)
    (drv4953_6 z hz) (drv421_6 z hz)

theorem drv5106_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (7 : Fin 8) t))
      (n6497 z) (z 7) :=
  update_mul_at z 7 n4953 n421 (n147 z) (n2322 z)
    (drv4953_7 z hz) (drv421_7 z hz)

theorem drv5107_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (0 : Fin 8) t))
      (n6342 z) (z 0) :=
  (drv5105_0 z hz).add (drv5106_0 z hz)

theorem drv5107_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (1 : Fin 8) t))
      (n6368 z) (z 1) :=
  (drv5105_1 z hz).add (drv5106_1 z hz)

theorem drv5107_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (2 : Fin 8) t))
      (n6394 z) (z 2) :=
  (drv5105_2 z hz).add (drv5106_2 z hz)

theorem drv5107_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (3 : Fin 8) t))
      (n6420 z) (z 3) :=
  (drv5105_3 z hz).add (drv5106_3 z hz)

theorem drv5107_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (4 : Fin 8) t))
      (n6443 z) (z 4) :=
  (drv5105_4 z hz).add (drv5106_4 z hz)

theorem drv5107_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (5 : Fin 8) t))
      (n6464 z) (z 5) :=
  (drv5105_5 z hz).add (drv5106_5 z hz)

theorem drv5107_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (6 : Fin 8) t))
      (n6481 z) (z 6) :=
  (drv5105_6 z hz).add (drv5106_6 z hz)

theorem drv5107_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (7 : Fin 8) t))
      (n6498 z) (z 7) :=
  (drv5105_7 z hz).add (drv5106_7 z hz)

theorem drv5108_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (0 : Fin 8) t))
      (n6344 z) (z 0) :=
  update_mul_at z 0 n4978 n575 (n147 z) (n2535 z)
    (drv4978_0 z hz) (drv575_0 z hz)

theorem drv5108_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (1 : Fin 8) t))
      (n6370 z) (z 1) :=
  update_mul_at z 1 n4978 n575 (n147 z) (n2756 z)
    (drv4978_1 z hz) (drv575_1 z hz)

theorem drv5108_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (2 : Fin 8) t))
      (n6396 z) (z 2) :=
  update_mul_at z 2 n4978 n575 (n147 z) (n2921 z)
    (drv4978_2 z hz) (drv575_2 z hz)

theorem drv5108_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (3 : Fin 8) t))
      (n6422 z) (z 3) :=
  update_mul_at z 3 n4978 n575 (n147 z) (n3022 z)
    (drv4978_3 z hz) (drv575_3 z hz)

theorem drv5108_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (4 : Fin 8) t))
      (n6445 z) (z 4) :=
  update_mul_at z 4 n4978 n575 (n147 z) (n3081 z)
    (drv4978_4 z hz) (drv575_4 z hz)

theorem drv5108_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (5 : Fin 8) t))
      (n6466 z) (z 5) :=
  update_mul_at z 5 n4978 n575 (n147 z) (n3111 z)
    (drv4978_5 z hz) (drv575_5 z hz)

theorem drv5108_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (6 : Fin 8) t))
      (n6483 z) (z 6) :=
  update_mul_at z 6 n4978 n575 (n147 z) (n3116 z)
    (drv4978_6 z hz) (drv575_6 z hz)

theorem drv5108_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (7 : Fin 8) t))
      (n6500 z) (z 7) :=
  update_mul_at z 7 n4978 n575 (n147 z) (n3121 z)
    (drv4978_7 z hz) (drv575_7 z hz)

theorem drv5109_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (0 : Fin 8) t))
      (n6345 z) (z 0) :=
  (drv5107_0 z hz).add (drv5108_0 z hz)

theorem drv5109_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (1 : Fin 8) t))
      (n6371 z) (z 1) :=
  (drv5107_1 z hz).add (drv5108_1 z hz)

theorem drv5109_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (2 : Fin 8) t))
      (n6397 z) (z 2) :=
  (drv5107_2 z hz).add (drv5108_2 z hz)

theorem drv5109_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (3 : Fin 8) t))
      (n6423 z) (z 3) :=
  (drv5107_3 z hz).add (drv5108_3 z hz)

theorem drv5109_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (4 : Fin 8) t))
      (n6446 z) (z 4) :=
  (drv5107_4 z hz).add (drv5108_4 z hz)

theorem drv5109_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (5 : Fin 8) t))
      (n6467 z) (z 5) :=
  (drv5107_5 z hz).add (drv5108_5 z hz)

theorem drv5109_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (6 : Fin 8) t))
      (n6484 z) (z 6) :=
  (drv5107_6 z hz).add (drv5108_6 z hz)

theorem drv5109_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (7 : Fin 8) t))
      (n6501 z) (z 7) :=
  (drv5107_7 z hz).add (drv5108_7 z hz)

theorem drv5110_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (0 : Fin 8) t))
      (n6347 z) (z 0) :=
  update_mul_at z 0 n5001 n711 (n147 z) (n3314 z)
    (drv5001_0 z hz) (drv711_0 z hz)

theorem drv5110_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (1 : Fin 8) t))
      (n6373 z) (z 1) :=
  update_mul_at z 1 n5001 n711 (n147 z) (n3465 z)
    (drv5001_1 z hz) (drv711_1 z hz)

theorem drv5110_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (2 : Fin 8) t))
      (n6399 z) (z 2) :=
  update_mul_at z 2 n5001 n711 (n147 z) (n3668 z)
    (drv5001_2 z hz) (drv711_2 z hz)

theorem drv5110_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (3 : Fin 8) t))
      (n6425 z) (z 3) :=
  update_mul_at z 3 n5001 n711 (n147 z) (n3774 z)
    (drv5001_3 z hz) (drv711_3 z hz)

theorem drv5110_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (4 : Fin 8) t))
      (n6448 z) (z 4) :=
  update_mul_at z 4 n5001 n711 (n147 z) (n3833 z)
    (drv5001_4 z hz) (drv711_4 z hz)

theorem drv5110_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (5 : Fin 8) t))
      (n6469 z) (z 5) :=
  update_mul_at z 5 n5001 n711 (n147 z) (n3863 z)
    (drv5001_5 z hz) (drv711_5 z hz)

theorem drv5110_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (6 : Fin 8) t))
      (n6486 z) (z 6) :=
  update_mul_at z 6 n5001 n711 (n147 z) (n3868 z)
    (drv5001_6 z hz) (drv711_6 z hz)

theorem drv5110_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (7 : Fin 8) t))
      (n6503 z) (z 7) :=
  update_mul_at z 7 n5001 n711 (n147 z) (n3873 z)
    (drv5001_7 z hz) (drv711_7 z hz)

theorem drv5111_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (0 : Fin 8) t))
      (n6348 z) (z 0) :=
  (drv5109_0 z hz).add (drv5110_0 z hz)

theorem drv5111_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (1 : Fin 8) t))
      (n6374 z) (z 1) :=
  (drv5109_1 z hz).add (drv5110_1 z hz)

theorem drv5111_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (2 : Fin 8) t))
      (n6400 z) (z 2) :=
  (drv5109_2 z hz).add (drv5110_2 z hz)

theorem drv5111_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (3 : Fin 8) t))
      (n6426 z) (z 3) :=
  (drv5109_3 z hz).add (drv5110_3 z hz)

theorem drv5111_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (4 : Fin 8) t))
      (n6449 z) (z 4) :=
  (drv5109_4 z hz).add (drv5110_4 z hz)

theorem drv5111_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (5 : Fin 8) t))
      (n6470 z) (z 5) :=
  (drv5109_5 z hz).add (drv5110_5 z hz)

theorem drv5111_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (6 : Fin 8) t))
      (n6487 z) (z 6) :=
  (drv5109_6 z hz).add (drv5110_6 z hz)

theorem drv5111_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (7 : Fin 8) t))
      (n6504 z) (z 7) :=
  (drv5109_7 z hz).add (drv5110_7 z hz)

theorem drv5112_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (0 : Fin 8) t))
      (n6350 z) (z 0) :=
  update_mul_at z 0 n5023 n829 (n147 z) (n4040 z)
    (drv5023_0 z hz) (drv829_0 z hz)

theorem drv5112_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (1 : Fin 8) t))
      (n6376 z) (z 1) :=
  update_mul_at z 1 n5023 n829 (n147 z) (n4130 z)
    (drv5023_1 z hz) (drv829_1 z hz)

theorem drv5112_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (2 : Fin 8) t))
      (n6402 z) (z 2) :=
  update_mul_at z 2 n5023 n829 (n147 z) (n4222 z)
    (drv5023_2 z hz) (drv829_2 z hz)

theorem drv5112_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (3 : Fin 8) t))
      (n6428 z) (z 3) :=
  update_mul_at z 3 n5023 n829 (n147 z) (n4396 z)
    (drv5023_3 z hz) (drv829_3 z hz)

theorem drv5112_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (4 : Fin 8) t))
      (n6451 z) (z 4) :=
  update_mul_at z 4 n5023 n829 (n147 z) (n4485 z)
    (drv5023_4 z hz) (drv829_4 z hz)

theorem drv5112_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (5 : Fin 8) t))
      (n6472 z) (z 5) :=
  update_mul_at z 5 n5023 n829 (n147 z) (n4518 z)
    (drv5023_5 z hz) (drv829_5 z hz)

theorem drv5112_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (6 : Fin 8) t))
      (n6489 z) (z 6) :=
  update_mul_at z 6 n5023 n829 (n147 z) (n4523 z)
    (drv5023_6 z hz) (drv829_6 z hz)

theorem drv5112_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (7 : Fin 8) t))
      (n6506 z) (z 7) :=
  update_mul_at z 7 n5023 n829 (n147 z) (n4528 z)
    (drv5023_7 z hz) (drv829_7 z hz)

theorem drv5113_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (0 : Fin 8) t))
      (n6351 z) (z 0) :=
  (drv5111_0 z hz).add (drv5112_0 z hz)

theorem drv5113_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (1 : Fin 8) t))
      (n6377 z) (z 1) :=
  (drv5111_1 z hz).add (drv5112_1 z hz)

theorem drv5113_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (2 : Fin 8) t))
      (n6403 z) (z 2) :=
  (drv5111_2 z hz).add (drv5112_2 z hz)

theorem drv5113_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (3 : Fin 8) t))
      (n6429 z) (z 3) :=
  (drv5111_3 z hz).add (drv5112_3 z hz)

theorem drv5113_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (4 : Fin 8) t))
      (n6452 z) (z 4) :=
  (drv5111_4 z hz).add (drv5112_4 z hz)

theorem drv5113_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (5 : Fin 8) t))
      (n6473 z) (z 5) :=
  (drv5111_5 z hz).add (drv5112_5 z hz)

theorem drv5113_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (6 : Fin 8) t))
      (n6490 z) (z 6) :=
  (drv5111_6 z hz).add (drv5112_6 z hz)

theorem drv5113_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (7 : Fin 8) t))
      (n6507 z) (z 7) :=
  (drv5111_7 z hz).add (drv5112_7 z hz)

theorem drv5114_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (0 : Fin 8) t))
      (n6353 z) (z 0) :=
  update_mul_at z 0 n5044 n903 (n147 z) (n4631 z)
    (drv5044_0 z hz) (drv903_0 z hz)

theorem drv5114_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (1 : Fin 8) t))
      (n6379 z) (z 1) :=
  update_mul_at z 1 n5044 n903 (n147 z) (n4680 z)
    (drv5044_1 z hz) (drv903_1 z hz)

theorem drv5114_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (2 : Fin 8) t))
      (n6405 z) (z 2) :=
  update_mul_at z 2 n5044 n903 (n147 z) (n4729 z)
    (drv5044_2 z hz) (drv903_2 z hz)

theorem drv5114_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (3 : Fin 8) t))
      (n6431 z) (z 3) :=
  update_mul_at z 3 n5044 n903 (n147 z) (n4801 z)
    (drv5044_3 z hz) (drv903_3 z hz)

theorem drv5114_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (4 : Fin 8) t))
      (n6454 z) (z 4) :=
  update_mul_at z 4 n5044 n903 (n147 z) (n4906 z)
    (drv5044_4 z hz) (drv903_4 z hz)

theorem drv5114_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (5 : Fin 8) t))
      (n6475 z) (z 5) :=
  update_mul_at z 5 n5044 n903 (n147 z) (n4936 z)
    (drv5044_5 z hz) (drv903_5 z hz)

theorem drv5114_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (6 : Fin 8) t))
      (n6492 z) (z 6) :=
  update_mul_at z 6 n5044 n903 (n147 z) (n4941 z)
    (drv5044_6 z hz) (drv903_6 z hz)

theorem drv5114_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (7 : Fin 8) t))
      (n6509 z) (z 7) :=
  update_mul_at z 7 n5044 n903 (n147 z) (n4946 z)
    (drv5044_7 z hz) (drv903_7 z hz)

theorem drv5115_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (0 : Fin 8) t))
      (n6354 z) (z 0) :=
  (drv5113_0 z hz).add (drv5114_0 z hz)

theorem drv5115_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (1 : Fin 8) t))
      (n6380 z) (z 1) :=
  (drv5113_1 z hz).add (drv5114_1 z hz)

theorem drv5115_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (2 : Fin 8) t))
      (n6406 z) (z 2) :=
  (drv5113_2 z hz).add (drv5114_2 z hz)

theorem drv5115_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (3 : Fin 8) t))
      (n6432 z) (z 3) :=
  (drv5113_3 z hz).add (drv5114_3 z hz)

theorem drv5115_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (4 : Fin 8) t))
      (n6455 z) (z 4) :=
  (drv5113_4 z hz).add (drv5114_4 z hz)

theorem drv5115_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (5 : Fin 8) t))
      (n6476 z) (z 5) :=
  (drv5113_5 z hz).add (drv5114_5 z hz)

theorem drv5115_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (6 : Fin 8) t))
      (n6493 z) (z 6) :=
  (drv5113_6 z hz).add (drv5114_6 z hz)

theorem drv5115_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (7 : Fin 8) t))
      (n6510 z) (z 7) :=
  (drv5113_7 z hz).add (drv5114_7 z hz)

theorem drv5116_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (0 : Fin 8) t))
      (n6355 z) (z 0) :=
  (drv5115_0 z hz).neg

theorem drv5116_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (1 : Fin 8) t))
      (n6381 z) (z 1) :=
  (drv5115_1 z hz).neg

theorem drv5116_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (2 : Fin 8) t))
      (n6407 z) (z 2) :=
  (drv5115_2 z hz).neg

theorem drv5116_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (3 : Fin 8) t))
      (n6433 z) (z 3) :=
  (drv5115_3 z hz).neg

theorem drv5116_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (4 : Fin 8) t))
      (n6456 z) (z 4) :=
  (drv5115_4 z hz).neg

theorem drv5116_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (5 : Fin 8) t))
      (n6477 z) (z 5) :=
  (drv5115_5 z hz).neg

theorem drv5116_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (6 : Fin 8) t))
      (n6494 z) (z 6) :=
  (drv5115_6 z hz).neg

theorem drv5116_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (7 : Fin 8) t))
      (n6511 z) (z 7) :=
  (drv5115_7 z hz).neg

theorem drv5117_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (0 : Fin 8) t))
      (n6356 z) (z 0) :=
  (drv7_0 z hz).add (drv5116_0 z hz)

theorem drv5117_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (1 : Fin 8) t))
      (n6382 z) (z 1) :=
  (drv7_1 z hz).add (drv5116_1 z hz)

theorem drv5117_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (2 : Fin 8) t))
      (n6408 z) (z 2) :=
  (drv7_2 z hz).add (drv5116_2 z hz)

theorem drv5117_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (3 : Fin 8) t))
      (n6434 z) (z 3) :=
  (drv7_3 z hz).add (drv5116_3 z hz)

theorem drv5117_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (4 : Fin 8) t))
      (n6457 z) (z 4) :=
  (drv7_4 z hz).add (drv5116_4 z hz)

theorem drv5117_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (5 : Fin 8) t))
      (n6478 z) (z 5) :=
  (drv7_5 z hz).add (drv5116_5 z hz)

theorem drv5117_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (6 : Fin 8) t))
      (n6495 z) (z 6) :=
  (drv7_6 z hz).add (drv5116_6 z hz)

theorem drv5117_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (7 : Fin 8) t))
      (n6512 z) (z 7) :=
  (drv7_7 z hz).add (drv5116_7 z hz)

end DiskCovering.N27.Root.Circuit
