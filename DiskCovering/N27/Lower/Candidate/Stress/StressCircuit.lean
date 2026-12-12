module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Part01
public import DiskCovering.Exact.Interval.ArithmeticDAG
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit
open Certificates.Circuit.Upper.StressChart (v10 v133 v152 v169 v172 v180 v187 v189 v213 v275 v317 v337 v358 v362 v383 v386 v392 v412 v425 v435 v441 v446 v452 v456 v465 v472 v479 v481 v484 v486 v488 v491 v493 v495 v497 v499 v501 v503 v505 v508 v510 v512 v516 v518 v521 v523 v526 v528 v530 v533 v535 v539 v541 v543 v546 v548 v550 v553 v555 v556 v557 v558 v559 v560 v561 v562 v564 v566 v568 v599 v625 v651 v680 v709 v714 v718 v722 v727 v732)

open scoped Matrix

noncomputable def tangent (z : Root.Vector) : Matrix (Fin 21) (Fin 5) ℝ :=
(fun | 0 => ![v152 z, v152 z, v152 z, v169 z, v172 z] | 1 => ![v180 z, v180 z, v180 z, v187 z, v189 z] | 2 => ![v275 z, v317 z, v337 z, v362 z, v386 z] | 3 => ![v412 z, v425 z, v435 z, v446 z, v456 z] | 4 => ![v465 z, v472 z, v479 z, v479 z, v481 z] | 5 => ![v484 z, v486 z, v486 z, v486 z, v488 z] | 6 => ![v491 z, v493 z, v495 z, v495 z, v497 z] | 7 => ![v499 z, v501 z, v503 z, v503 z, v505 z] | 8 => ![v508 z, v510 z, v510 z, v510 z, v512 z] | 9 => ![v518 z, v523 z, v528 z, v530 z, v535 z] | 10 => ![v541 z, v543 z, v548 z, v550 z, v555 z] | 11 => ![v516 z, v521 z, v526 z, v521 z, v533 z] | 12 => ![v539 z, v539 z, v546 z, v539 z, v553 z] | 13 => ![v556 z, v557 z, v558 z, v558 z, v559 z] | 14 => ![v560 z, v561 z, v561 z, v561 z, v562 z] | 15 => ![v564 z, v566 z, v566 z, v566 z, v568 z] | 16 => ![v213 z, v213 z, v213 z, v358 z, v383 z] | 17 => ![v392 z, v392 z, v392 z, v441 z, v452 z] | 18 => ![v599 z, v625 z, v651 z, v680 z, v709 z] | 19 => ![v714 z, v718 z, v722 z, v727 z, v732 z] | _ => ![v133 z, v133 z, v133 z, v133 z, v10 z])

end DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit
