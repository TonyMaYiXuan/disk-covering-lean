module

public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N30.Lower.B16.StarAngleSupport
meta import DiskCovering.N30.Lower.B16.StarAngleSupport

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16.Individual.StarPayments

open DiskCovering.N30.Lower.B16.StarAngleSupport

def credit (d : ℕ) : ℕ :=
  match d with
  | 4 => 966 | 5 => 270 | 6 => 0 | 7 => 207 | 8 => 734 | 9 => 1474
  | k => if 10≤k then 2356 else 0

def slopeData (k : ℕ) : ℚ × ℚ :=
  match k with
  | 4 => (-(63/100),20470/10000)
  | 5 => (-(1/2),93667/50000)
  | 7 => (4/10,91032/100000)
  | 8 => (71/100,64954/100000)
  | 9 => (94/100,47901/100000)
  | _ => (1118/1000,36091/100000)

/-- The area coefficient needs to be nonnegative only when the degree is
clamped at ten. At smaller degrees the certificate uses the exact degree. -/
def ok (k : ℕ) : Bool :=
  let (p,a) := slopeData k
  check (-p) a 19 0 (13/4) && decide (
    (credit k:ℚ)/1000 ≤ k*(1299038/1000000-a) -
      p*(2*(if 0≤p then 3141593/1000000 else 3141592/1000000)) ∧ (k = 10 → a < 1299038/1000000))

theorem signed_checks : ∀ i : Fin 7, i.val+4≠6 → ok (i.val+4)=true := by native_decide

end DiskCovering.N30.Lower.Classification.B16.Individual.StarPayments
