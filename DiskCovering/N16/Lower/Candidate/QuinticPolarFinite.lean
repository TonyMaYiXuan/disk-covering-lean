module

public import DiskCovering.N16.Lower.Candidate.QuinticTableSemantics
meta import DiskCovering.N16.Lower.Candidate.QuinticTableSemantics

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticPolarFinite

open DiskCovering.N16.Root

open scoped BigOperators
open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.QuinticTableSemantics

abbrev TupleIndex := Fin 5
abbrev Sign := Fin 3

def signInt (s : Sign) : Int :=
  if s.val = 0 then -1 else if s.val = 1 then 0 else 1

def plusNat (s : TupleIndex → Int) : Nat :=
  ∑ i : TupleIndex, if s i = 1 then 1 else 0

def minusNat (s : TupleIndex → Int) : Nat :=
  ∑ i : TupleIndex, if s i = -1 then 1 else 0

def elementaryInt (s : TupleIndex → Int) (k : Fin 6) : Int :=
  match k.val with
  | 0 => 1
  | 1 => s 0 + s 1 + s 2 + s 3 + s 4
  | 2 => s 0*s 1 + s 0*s 2 + s 0*s 3 + s 0*s 4 +
      s 1*s 2 + s 1*s 3 + s 1*s 4 + s 2*s 3 + s 2*s 4 + s 3*s 4
  | 3 => s 0*s 1*s 2 + s 0*s 1*s 3 + s 0*s 1*s 4 +
      s 0*s 2*s 3 + s 0*s 2*s 4 + s 0*s 3*s 4 +
      s 1*s 2*s 3 + s 1*s 2*s 4 + s 1*s 3*s 4 + s 2*s 3*s 4
  | 4 => s 0*s 1*s 2*s 3 + s 0*s 1*s 2*s 4 +
      s 0*s 1*s 3*s 4 + s 0*s 2*s 3*s 4 + s 1*s 2*s 3*s 4
  | 5 => s 0*s 1*s 2*s 3*s 4
  | _ => 0

def signTableCheck : Bool :=
  allFin (fun p : (TupleIndex → Sign) × Fin 6 =>
    decide (
      (elementaryInt (fun i => signInt (p.1 i)) p.2 : ℚ) /
          (Nat.factorial p.2.val : ℚ) =
        (Nat.choose 5 p.2.val : ℚ) *
          averageCoefficient (plusNat (fun i => signInt (p.1 i)))
            (minusNat (fun i => signInt (p.1 i))) p.2.val))

theorem signTableCheck_true : signTableCheck = true := by
  native_decide

theorem elementary_table (s : TupleIndex → Sign) (k : Fin 6) :
    (elementaryInt (fun i => signInt (s i)) k : ℚ) /
        (Nat.factorial k.val : ℚ) =
      (Nat.choose 5 k.val : ℚ) *
        averageCoefficient (plusNat (fun i => signInt (s i)))
          (minusNat (fun i => signInt (s i))) k.val := by
  have hcheck : allFin (fun p : (TupleIndex → Sign) × Fin 6 =>
      (elementaryInt (fun i => signInt (p.1 i)) p.2 : ℚ) /
          (Nat.factorial p.2.val : ℚ) =
        (Nat.choose 5 p.2.val : ℚ) *
          averageCoefficient (plusNat (fun i => signInt (p.1 i)))
            (minusNat (fun i => signInt (p.1 i))) p.2.val) = true := by
    simpa [signTableCheck] using signTableCheck_true
  exact (allFin_eq_true_iff (P := fun p : (TupleIndex → Sign) × Fin 6 =>
      (elementaryInt (fun i => signInt (p.1 i)) p.2 : ℚ) /
          (Nat.factorial p.2.val : ℚ) =
        (Nat.choose 5 p.2.val : ℚ) *
          averageCoefficient (plusNat (fun i => signInt (p.1 i)))
            (minusNat (fun i => signInt (p.1 i))) p.2.val)).mp hcheck (s, k)

end DiskCovering.N16.Lower.Candidate.QuinticPolarFinite
