module

public import DiskCovering.N23.Lower.Candidate.Chebyshev
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

/-! Generated exact coefficient polynomials, independently verified below
by polynomial identities. All lists are in increasing powers of R. -/
namespace DiskCovering.N23.Lower.Candidate.ChebyshevInput
open Exact.Interval

noncomputable def eval : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a::tail, x => (a:ℝ)+x*eval tail x

def enclose : List ℚ → Bounds → Bounds
  | [], _ => pointBounds 0
  | a::tail, x => addBounds (pointBounds a) (mulBounds x (enclose tail x))

theorem enclose_sound (p : List ℚ) {b : Bounds} {x : ℝ}
    (hx : Contains b x) : Contains (enclose p b) (eval p x) := by
  induction p with
  | nil => simpa only [enclose, eval, Rat.cast_zero] using pointBounds_contains 0
  | cons a tail ih =>
    exact addBounds_contains (pointBounds_contains a) (mulBounds_contains hx ih)

def cosCheb : Fin 13 → List ℚ := ![[1, 0, (-1/4), 0, (1/64), 0, (-1/2304), 0, (1/147456), 0, (-1/14745600), 0, (1/2123366400)],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, (-1/4), 0, (1/48), 0, (-1/1536), 0, (1/92160), 0, (-1/8847360), 0, (1/1238630400)],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, (1/192), 0, (-1/3840), 0, (1/184320), 0, (-1/15482880), 0, (1/1981808640)],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, (-1/23040), 0, (1/645120), 0, (-1/41287680), 0, (1/4459069440)],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, (1/5160960), 0, (-1/185794560), 0, (1/14863564800)],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1/1857945600), 0, (1/81749606400)],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/980995276800)]]
def sinCheb : Fin 13 → List ℚ := ![[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, (-1/8), 0, (1/192), 0, (-1/9216), 0, (1/737280), 0, (-1/88473600), 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, (-1/24), 0, (1/384), 0, (-1/15360), 0, (1/1105920), 0, (-1/123863040), 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, (1/1920), 0, (-1/46080), 0, (1/2580480), 0, (-1/247726080), 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, (-1/322560), 0, (1/10321920), 0, (-1/743178240), 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, (1/92897280), 0, (-1/3715891200), 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1/40874803200), 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def cosPower : Fin 7 → List ℚ := ![[1, 0, 0, 0, 0, 0, 0, 0, (-1/5160960), 0, (1/206438400), 0, (-1/17836277760)],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, (-1/2), 0, 0, 0, 0, 0, (1/161280), 0, (-1/6881280), 0, (1/619315200)],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, (1/24), 0, 0, 0, (-1/32256), 0, (1/1548288), 0, (-1/148635648)],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, (-1/720), 0, (1/20160), 0, (-1/1290240), 0, (1/139345920)]]
def sinPower : Fin 7 → List ℚ := ![[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, (-1/46080), 0, (1/1720320), 0, (-1/137625600), 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, (-1/6), 0, 0, 0, (1/5760), 0, (-1/241920), 0, (1/20643840), 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, (1/120), 0, (-1/2880), 0, (1/161280), 0, (-1/15482880), 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem cosCheb_eq (j : Fin 13) (R : ℝ) :
    eval (cosCheb j) R = DiskCovering.N23.Lower.Candidate.Chebyshev.cosCoefficient R j := by
  fin_cases j <;> norm_num [cosCheb, eval, DiskCovering.N23.Lower.Candidate.Chebyshev.cosCoefficient] <;> ring

theorem sinCheb_eq (j : Fin 13) (R : ℝ) :
    eval (sinCheb j) R = DiskCovering.N23.Lower.Candidate.Chebyshev.sinCoefficient R j := by
  fin_cases j <;> norm_num [sinCheb, eval, DiskCovering.N23.Lower.Candidate.Chebyshev.sinCoefficient] <;> ring

theorem cosPower_eq (j : Fin 7) (R : ℝ) :
    eval (cosPower j) R = DiskCovering.N23.Lower.Candidate.Chebyshev.cosPower R j := by
  fin_cases j <;> norm_num [cosPower, eval, DiskCovering.N23.Lower.Candidate.Chebyshev.cosPower,
    DiskCovering.N23.Lower.Candidate.Chebyshev.cosCoefficient] <;> ring

theorem sinPower_eq (j : Fin 7) (R : ℝ) :
    eval (sinPower j) R = DiskCovering.N23.Lower.Candidate.Chebyshev.sinPower R j := by
  fin_cases j <;> norm_num [sinPower, eval, DiskCovering.N23.Lower.Candidate.Chebyshev.sinPower,
    DiskCovering.N23.Lower.Candidate.Chebyshev.sinCoefficient] <;> ring

end DiskCovering.N23.Lower.Candidate.ChebyshevInput
