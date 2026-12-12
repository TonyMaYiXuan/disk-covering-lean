module

public import DiskCovering.N28.Lower.Candidate.Bernstein.Modes
public import DiskCovering.N28.Lower.Candidate.Fourier
meta import DiskCovering.N28.Lower.Candidate.Bernstein.Modes
meta import DiskCovering.N28.Lower.Candidate.Fourier

@[expose] public section

/-! Every nonconstant raw pair or quadruple occurs once in an explicit
frequency bucket. Opposite signs have the same directional Hessian. -/
namespace DiskCovering.N28.Lower.Candidate.Bernstein.Grouping
open scoped BigOperators
open DiskCovering.Energy.Harmonic.HarmonicFourier DiskCovering.N28.Lower.Candidate.ChordBudget DiskCovering.N28.Lower.Candidate.Response DiskCovering.N28.Lower.Candidate.Fourier

abbrev Raw := RawMode 16
def Q : Int := 2^80
def target : Int := radiusSqQNum
def denominator : Int := 25*target*Q^4
def coeffQ (m : Mode) : ℚ := (m.numerator : ℚ)/(denominator : ℚ)
abbrev dNum := diffNum
def wNum (e : Fin 113) := weightDyadicQNum e

def pairVec (p : Fin 16 × Fin 16) (e : Fin 113) := dNum e p.1 * dNum e p.2
def rawNum : Raw → Int
  | .inl p => 21*target*Q * ∑ e, wNum e * pairVec p e
  | .inr (p,q) => 2 * ∑ e, wNum e * (pairVec p e * pairVec q e)

def atCoord (m : Mode) (i : Fin 16) : Int :=
  (m.frequency.map fun t => if t.1=i then t.2 else 0).sum
noncomputable def modePhase (m : Mode) (θ : Fin 16 → ℝ) := integerPhase (atCoord m) θ

def units (m : Mode) (sign : Int) : List (Fin 16) :=
  m.frequency.flatMap fun t => List.replicate ((sign*t.2).toNat) t.1

def quartets (a b c d : Fin 16) : List Raw :=
  [Sum.inr ((a,c),(b,d)),Sum.inr ((b,c),(a,d)),Sum.inr ((a,d),(b,c)),Sum.inr ((b,d),(a,c)),
   Sum.inr ((c,a),(d,b)),Sum.inr ((d,a),(c,b)),Sum.inr ((c,b),(d,a)),Sum.inr ((d,b),(c,a))]

def bucket (m : Mode) : List Raw :=
  match units m 1,units m (-1) with
  | [a],[b] => [Sum.inl (a,b),Sum.inl (b,a)] ++
      (List.finRange 16).flatMap fun i => (quartets a i b i).eraseDups
  | [a,b],[c,d] => (quartets a b c d).eraseDups
  | _,_ => []

def rawId : Raw → Nat
  | .inl (i,j) => 16*i.val+j.val
  | .inr ((i,j),(k,l)) => 256+((16*i.val+j.val)*16+k.val)*16+l.val

def rawOrder (a b : Raw) := decide (rawId a ≤ rawId b)
def pairs : List (Fin 16 × Fin 16) := (List.finRange 16).flatMap fun i => (List.finRange 16).map fun j => (i,j)
def allRaw : List Raw := pairs.map Sum.inl ++ pairs.flatMap fun p => pairs.map fun q => Sum.inr (p,q)
def constRaw (r : Raw) : Bool := decide (∀ i, rawFrequency r i=0)
def constantBucket := allRaw.filter constRaw

theorem partition_checked : (actualModes.flatMap bucket ++ constantBucket).mergeSort rawOrder =
    allRaw.mergeSort rawOrder := by native_decide

theorem frequencies_checked : actualModes.all (fun m => (bucket m).all fun r =>
    decide ((∀ i, rawFrequency r i = atCoord m i) ∨ (∀ i, rawFrequency r i = -atCoord m i))) = true := by
  native_decide

/-- The numerator check aggregates integer moments of the actual dyadic
network. No rational gcd is required inside the 113-rod contractions. -/
theorem numerators_checked : actualModes.all (fun m =>
    decide (m.numerator = ((bucket m).map rawNum).sum)) = true := by native_decide

theorem target_pos : 0 < target := by native_decide

end DiskCovering.N28.Lower.Candidate.Bernstein.Grouping
