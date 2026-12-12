module

public import DiskCovering.N15.Lower.Residual.ForceSoundness
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle

@[expose] public section

/-! Entire-arc soundness of the rounded halfplanes used in the N15 force
leaves. The checker computes rational Taylor bounds in Lean. Its conclusion
holds for every real turn in the interval, including the endpoints.

The original Python normal is retained. The imported offset is rounded
slightly farther outward so that the shared 25-term rational Taylor kernel
can certify it without relying on the Python trigonometric evaluator.
-/

namespace DiskCovering.N15.Lower.Residual.Forest
open Geometry.Basic (dot length)

open Geometry.UnitDiskVoronoi

def normalScale : ℚ := 10^15
def offsetScale : ℚ := 10^18

structure ArcCap where
  lo : ℚ
  hi : ℚ
  normal : IntPoint
  offset : ℤ
  deriving Repr, DecidableEq

def ArcCap.mid (a : ArcCap) : ℚ := (a.lo + a.hi) / 2
def ArcCap.half (a : ArcCap) : ℚ := (a.hi - a.lo) / 2

def ArcCap.check (a : ArcCap) : Bool :=
  decide (0 ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi ≤ 1 ∧ a.hi - a.lo < 1/2) &&
  Exact.Interval.RationalTrig.checkCosTurn a.mid
    (((a.normal.x : ℚ) - 1) / normalScale)
    (((a.normal.x : ℚ) + 1) / normalScale) &&
  Exact.Interval.RationalTrig.checkSinTurn a.mid
    (((a.normal.y : ℚ) - 1) / normalScale)
    (((a.normal.y : ℚ) + 1) / normalScale) &&
  decide ((a.offset : ℚ) / offsetScale ≤
    (Exact.Interval.RationalTrig.cosTurnBounds a.half).1 - 2 / normalScale)

private theorem product_error {a b ε : ℝ}
    (ha : |a| ≤ ε) (hb : |b| ≤ 1) (hε : 0 ≤ ε) :
    -ε ≤ a*b := by
  have hm : |a*b| ≤ ε := by
    rw [abs_mul]
    calc
      |a| * |b| ≤ ε*1 := mul_le_mul ha hb (abs_nonneg b) hε
      _ = ε := mul_one ε
  exact (abs_le.mp hm).1

/-- A midpoint normal bounds the whole closed short arc. -/
theorem midpoint_dot_lower {l h u : ℝ}
    (hlu : l ≤ u) (huh : u ≤ h) (hspan : h-l < 1/2) :
    Real.cos (2*Real.pi*((h-l)/2)) ≤
      dot (boundaryPoint ((l+h)/2)) (boundaryPoint u) := by
  rw [boundaryPoint_dot]
  have hwidth : 0 ≤ (h-l)/2 := by linarith
  have hdelta : |2*Real.pi*((l+h)/2-u)| ≤
      2*Real.pi*((h-l)/2) := by
    rw [abs_le]
    constructor <;> nlinarith [Real.pi_pos]
  have hbound : 2*Real.pi*((h-l)/2) ≤ Real.pi := by
    nlinarith [Real.pi_pos]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (abs_nonneg (2*Real.pi*((l+h)/2-u))) hbound hdelta
  simpa only [Real.cos_abs] using hc

/-- Checked integer halfplanes contain the entire specified real arc.
The conclusion has the exact scale used by `ForceCertificate.excludes`. -/
theorem ArcCap.sound (a : ArcCap) (ha : a.check = true)
    {u : ℝ} (hlo : (a.lo : ℝ) ≤ u) (hhi : u ≤ (a.hi : ℝ)) :
    (a.offset : ℝ) ≤ 1000 * dot a.normal.real (boundaryPoint u) := by
  simp only [ArcCap.check, Bool.and_eq_true_iff, decide_eq_true_eq] at ha
  rcases ha with ⟨⟨⟨hdom, hcos⟩, hsin⟩, hoff⟩
  obtain ⟨hl0, hlh, hh1, hspan⟩ := hdom
  have hm0 : 0 ≤ a.mid := by dsimp [ArcCap.mid]; linarith
  have hm1 : a.mid ≤ 1 := by dsimp [ArcCap.mid]; linarith
  have hh0 : 0 ≤ a.half := by dsimp [ArcCap.half]; linarith
  have hhB : a.half ≤ 1 := by dsimp [ArcCap.half]; linarith
  obtain ⟨hcx0,hcx1⟩ := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcos
  obtain ⟨hsy0,hsy1⟩ := Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hsin
  obtain ⟨hhalf,_⟩ := Exact.Interval.RationalTrig.cosTurn_enclosed a.half ⟨hh0,hhB⟩
  let ε : ℝ := 1 / 10^15
  let mid : ℝ := (a.mid : ℝ)
  let nx : ℝ := (a.normal.x : ℝ) / 10^15
  let ny : ℝ := (a.normal.y : ℝ) / 10^15
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hxerr : |nx - Real.cos (2*Real.pi*mid)| ≤ ε := by
    rw [abs_le]
    dsimp [normalScale] at hcx0 hcx1
    push_cast at hcx0 hcx1
    dsimp [nx, ε, mid]
    constructor <;> linarith
  have hyerr : |ny - Real.sin (2*Real.pi*mid)| ≤ ε := by
    rw [abs_le]
    dsimp [normalScale] at hsy0 hsy1
    push_cast at hsy0 hsy1
    dsimp [ny, ε, mid]
    constructor <;> linarith
  have hxprod := product_error hxerr (Real.abs_cos_le_one (2*Real.pi*u)) hε
  have hyprod := product_error hyerr (Real.abs_sin_le_one (2*Real.pi*u)) hε
  have hspanR : (a.hi : ℝ) - (a.lo : ℝ) < 1/2 := by
    have hh := (Rat.cast_lt (K := ℝ)).mpr hspan
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hh
  have hdot := midpoint_dot_lower hlo hhi hspanR
  have hmid : ((a.lo : ℝ)+(a.hi : ℝ))/2 = mid := by
    dsimp [mid,ArcCap.mid]
    push_cast
    ring
  have hhalfR : ((a.hi : ℝ)-(a.lo : ℝ))/2 = (a.half : ℝ) := by
    dsimp [ArcCap.half]
    push_cast
    ring
  rw [hmid,hhalfR] at hdot
  have hoffR : (a.offset : ℝ) / 10^18 ≤
      ((Exact.Interval.RationalTrig.cosTurnBounds a.half).1 : ℝ) - 2*ε := by
    have hh : (((a.offset : ℚ) / offsetScale : ℚ) : ℝ) ≤
        (((Exact.Interval.RationalTrig.cosTurnBounds a.half).1 - 2 / normalScale : ℚ) : ℝ) :=
      by exact_mod_cast hoff
    simpa [offsetScale,normalScale,ε,div_eq_mul_inv] using hh
  have hdot' : (a.offset : ℝ) / 10^18 ≤
      nx*Real.cos (2*Real.pi*u)+ny*Real.sin (2*Real.pi*u) := by
    dsimp only [dot,boundaryPoint] at hdot
    have htotal := add_le_add hdot (add_le_add hxprod hyprod)
    have hbound : Real.cos (2*Real.pi*(a.half : ℝ)) - 2*ε ≤
        nx*Real.cos (2*Real.pi*u)+ny*Real.sin (2*Real.pi*u) := by
      calc
        _ = Real.cos (2*Real.pi*(a.half : ℝ)) + (-ε + -ε) := by ring
        _ ≤ (Real.cos (2*Real.pi*mid)*Real.cos (2*Real.pi*u) +
            Real.sin (2*Real.pi*mid)*Real.sin (2*Real.pi*u)) +
            ((nx-Real.cos (2*Real.pi*mid))*Real.cos (2*Real.pi*u) +
            (ny-Real.sin (2*Real.pi*mid))*Real.sin (2*Real.pi*u)) := htotal
        _ = _ := by ring
    exact hoffR.trans ((sub_le_sub_right hhalf (2*ε)).trans hbound)
  dsimp [IntPoint.real,dot,boundaryPoint]
  dsimp [nx,ny] at hdot'
  nlinarith

theorem boundaryPoint_length (u : ℝ) : length (boundaryPoint u) = 1 := by
  rw [length, boundaryPoint_sqNorm]
  norm_num

end DiskCovering.N15.Lower.Residual.Forest
