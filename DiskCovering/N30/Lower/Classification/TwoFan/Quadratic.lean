module

public import DiskCovering.N30.Lower.Classification.TwoFan.Domain
public import DiskCovering.Energy.Analytic.QuadraticSimplex
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Prices
open Exact.Interval
structure Sample where
  co : Bounds
  si : Bounds

namespace Quadratic
open scoped BigOperators

def TrigValid (c : ℚ) (s : Sample) : Prop :=
  Exact.Interval.RationalTrig.checkCosRadian c s.co.lo s.co.hi = true ∧
  Exact.Interval.RationalTrig.checkSinRadian c s.si.lo s.si.hi = true
instance (c : ℚ) (s : Sample) : Decidable (TrigValid c s) := by unfold TrigValid; infer_instance

def vertex (R : ℚ) (a : Bool) := if a then -R else R
def coFactor (R : ℚ) (a b : Bool) : ℚ :=
  -(1-R^4/192)+(1/2-R^2/24)*vertex R a*vertex R b
def siFactor (R : ℚ) (a b : Bool) : ℚ :=
  (1-R^2/8)*(vertex R a+vertex R b)/2
def err (R : ℚ) : ℚ := R^3/24+R^4/192+R^5/120
def lower (R : ℚ) (s : Sample) (a b : Bool) : ℚ :=
  1+(scaleBounds s.co (coFactor R a b)).lo+(scaleBounds s.si (siFactor R a b)).lo-err R

theorem polar_lower (R c : ℚ) (s : Sample) (hR : 0 ≤ R) (h : TrigValid c s) (a b : Bool) :
    (lower R s a b : ℝ) ≤
      1+Energy.Analytic.QuadraticSimplex.polar (fun p => (vertex R p:ℝ))
        (-Real.cos c*(1-(R:ℝ)^4/192)) (Real.sin c*(1-(R:ℝ)^2/8))
        (-Real.cos c*(-1/2+(R:ℝ)^2/24)) a b - Energy.Analytic.TrigonometricQuadratic.error c R := by
  have hc : Contains s.co (Real.cos (c:ℝ)) := Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ h.1
  have hs : Contains s.si (Real.sin (c:ℝ)) := Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ h.2
  have hco := (scaleBounds_contains hc (coFactor R a b)).1
  have hsi := (scaleBounds_contains hs (siFactor R a b)).1
  have hr : 0 ≤ (R:ℝ) := by exact_mod_cast hR
  have he : Energy.Analytic.TrigonometricQuadratic.error c R ≤ (err R:ℝ) := by
    calc
      _ ≤ 1*(R:ℝ)^3/24 + 1*(R:ℝ)^4/192 + (R:ℝ)^5/120 := by
        unfold Energy.Analytic.TrigonometricQuadratic.error
        gcongr <;> first | exact Real.abs_sin_le_one _ | exact Real.abs_cos_le_one _
      _ = _ := by unfold err; push_cast; ring
  unfold lower Energy.Analytic.QuadraticSimplex.polar
  push_cast
  have hco_cast : (coFactor R a b : ℝ) =
      -(1-(R:ℝ)^4/192)+(1/2-(R:ℝ)^2/24)*(vertex R a:ℝ)*(vertex R b:ℝ) := by
    unfold coFactor
    push_cast
    rfl
  have hsi_cast : (siFactor R a b : ℝ) =
      (1-(R:ℝ)^2/8)*((vertex R a:ℝ)+(vertex R b:ℝ))/2 := by
    unfold siFactor
    push_cast
    rfl
  rw [hco_cast] at hco
  rw [hsi_cast] at hsi
  nlinarith only [hco,hsi,he]

theorem chord_lower (R c : ℚ) (s : Sample) (hR : 0 ≤ R) (h : TrigValid c s)
    (side : Fin 9 → Bool) (x : Fin 9 → ℝ) (hx : ∀ k, 0 ≤ x k) (hs : ∑ k,x k=1)
    (f : Fin 9 → Fin 9 → ℝ) (hf : ∀ k l, f k l ≤ (lower R s (side k) (side l):ℝ)) :
    Energy.Analytic.QuadraticSimplex.average x f ≤ 1-Real.cos ((c:ℝ)+∑ k,x k*(vertex R (side k):ℝ)) := by
  let z := fun k => (vertex R (side k):ℝ)
  have hr : 0 ≤ (R:ℝ) := by exact_mod_cast hR
  have hz (k : Fin 9) : |z k| ≤ (R:ℝ) := by
    cases hside : side k <;> simp [z,hside,vertex,abs_of_nonneg hr]
  have hb := Energy.Analytic.QuadraticSimplex.cosine_lower x z hx hs (-1) c R (fun k l => f k l-1) hz (by
    intro k l
    have hp := (hf k l).trans (polar_lower R c s hR h (side k) (side l))
    simp only [Energy.Analytic.QuadraticSimplex.cosinePolar,Energy.Analytic.QuadraticSimplex.polar,z,abs_neg,abs_one,one_mul,
      neg_one_mul,neg_neg] at hp ⊢
    linarith only [hp])
  have ha : Energy.Analytic.QuadraticSimplex.average x (fun k l => f k l-1) = Energy.Analytic.QuadraticSimplex.average x f-1 := by
    simp only [sub_eq_add_neg,Energy.Analytic.QuadraticSimplex.average_add,Energy.Analytic.QuadraticSimplex.average_const x hs]
  rw [ha] at hb
  dsimp [z] at hb
  linarith

end Quadratic
end DiskCovering.N30.Lower.Classification.TwoFan.Prices
