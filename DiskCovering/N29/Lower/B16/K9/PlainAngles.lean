module

public import DiskCovering.N29.Lower.B16.K9.PlainData
public import DiskCovering.N29.Root.Input
public import DiskCovering.N29.Lower.Classification.ArcLength
public import DiskCovering.Energy.Analytic.QuadraticSimplex
public import DiskCovering.Energy.Analytic.TrigonometricCubic
public import DiskCovering.Energy.Analytic.GapSimplex
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N29.Lower.B16.K9.PlainData
meta import DiskCovering.N29.Lower.Classification.ArcLength
meta import DiskCovering.Energy.Analytic.QuadraticSimplex
meta import DiskCovering.Energy.Analytic.TrigonometricCubic
meta import DiskCovering.Energy.Analytic.GapSimplex

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K9.Classification.SixteenNinePlain
open DiskCovering.N29.Lower.Classification (arcTurnCap)
open DiskCovering.N29.Lower.Classification Exact.Interval DiskCovering.Energy.Analytic.QuadraticSimplex
open scoped BigOperators
noncomputable section

def slack : ℚ := 16*arcTurnCap-1
def centerTurn (t : Fin 15) : ℚ := (t.val+1:ℚ)*arcTurnCap-slack/2
def wrapped (t : Fin 15) := if centerTurn t<0 then centerTurn t+1 else if 1<centerTurn t then centerTurn t-1 else centerTurn t
def code (t : Fin 15) (which : Fin 4) : ℚ := ((trig.get t).get which:ℚ)/grid
def cc (t : Fin 15) : Bounds := ⟨code t 0,code t 1⟩
def ss (t : Fin 15) : Bounds := ⟨code t 2,code t 3⟩
def half : Bounds := ⟨DiskCovering.Energy.Analytic.GapSimplex.piLower*slack,DiskCovering.Energy.Analytic.GapSimplex.piUpper*slack⟩
def H : ℝ := Real.pi*(slack:ℝ)
def center (t : Fin 15) : ℝ := 2*Real.pi*(centerTurn t:ℝ)
def signR (b : Bool) : ℝ := if b then -1 else 1
def signQ (b : Bool) : ℚ := if b then -1 else 1
def idx (b c : Bool) : Fin 3 := ⟨b.toNat+c.toNat,by cases b <;> cases c <;> decide⟩
def low (t : Fin 15) (b c : Bool) : ℚ := ((angleFloor.get t).get (idx b c):ℚ)/grid

private def charge (t : Fin 15) (b c : Bool) : Bounds :=
  let h2 := mulBounds half half
  let h3 := mulBounds h2 half
  let h4 := mulBounds h2 h2
  let lin := mulBounds (ss t) (subBounds (pointBounds 1) (scaleBounds h2 (1/8)))
  let mean := scaleBounds half ((signQ b+signQ c)/2)
  let prod := scaleBounds h2 (signQ b*signQ c/2)
  let tail := scaleBounds (addBounds (scaleBounds h3 (absUpper (ss t))) h4) (1/24)
  subBounds (addBounds (addBounds (subBounds (pointBounds 1) (cc t)) (mulBounds lin mean)) (mulBounds (cc t) prod)) tail

private theorem trig_checked : ∀ t,Exact.Interval.RationalTrig.checkCosTurn (wrapped t) (cc t).lo (cc t).hi=true ∧
    Exact.Interval.RationalTrig.checkSinTurn (wrapped t) (ss t).lo (ss t).hi=true := by native_decide
private theorem price_checked : ∀ t b c,low t b c≤(charge t b c).lo := by native_decide

theorem trig_sound (t : Fin 15) : Contains (cc t) (Real.cos (center t)) ∧ Contains (ss t) (Real.sin (center t)) := by
  have C := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ (trig_checked t).1
  have S := Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ (trig_checked t).2
  by_cases l : centerTurn t<0
  · simp only [wrapped,ite_eq_left l,Rat.cast_add,Rat.cast_one,mul_add,mul_one,Real.cos_add_two_pi,Real.sin_add_two_pi] at C S
    exact ⟨C,S⟩
  · by_cases h : 1<centerTurn t
    · simp only [wrapped,ite_eq_right l,ite_eq_left h,Rat.cast_sub,Rat.cast_one,mul_sub,mul_one,Real.cos_sub_two_pi,Real.sin_sub_two_pi] at C S
      exact ⟨C,S⟩
    · simpa [wrapped,l,h,Contains,center] using And.intro C S

private theorem slack_pos : 0<(slack:ℝ) := by norm_num [slack,arcTurnCap]
theorem hp : 0≤H := mul_nonneg Real.pi_pos.le slack_pos.le
theorem half_sound : Contains half H := by
  change ((DiskCovering.Energy.Analytic.GapSimplex.piLower*slack:ℚ):ℝ)≤_ ∧ _≤((DiskCovering.Energy.Analytic.GapSimplex.piUpper*slack:ℚ):ℝ)
  push_cast
  exact ⟨mul_le_mul_of_nonneg_right DiskCovering.Energy.Analytic.GapSimplex.pi_bounds.1.le slack_pos.le,
    mul_le_mul_of_nonneg_right DiskCovering.Energy.Analytic.GapSimplex.pi_bounds.2.le slack_pos.le⟩

def tail (t : Fin 15) : ℝ := ((absUpper (ss t):ℝ)*H^3+H^4)/24
def polynomial (t : Fin 15) (z : ℝ) : ℝ := 1-Real.cos (center t)+Real.sin (center t)*(1-H^2/8)*z+
  Real.cos (center t)*z^2/2-tail t

private theorem polar_bound (t : Fin 15) (a b : Bool) :
    (low t a b:ℝ) ≤ 1-Real.cos (center t)+Real.sin (center t)*(1-H^2/8)*(H*signR a+H*signR b)/2+
      Real.cos (center t)*(H*signR a)*(H*signR b)/2-tail t := by
  obtain ⟨C,S⟩ := trig_sound t
  have Q := mulBounds_contains half_sound half_sound
  have J := mulBounds_contains Q half_sound
  have K := mulBounds_contains Q Q
  have L := mulBounds_contains S (subBounds_contains (pointBounds_contains 1) (scaleBounds_contains Q (1/8)))
  have M := scaleBounds_contains half_sound ((signQ a+signQ b)/2)
  have P := scaleBounds_contains Q (signQ a*signQ b/2)
  have T := scaleBounds_contains (addBounds_contains (scaleBounds_contains J (absUpper (ss t))) K) (1/24)
  have V := subBounds_contains (addBounds_contains (addBounds_contains (subBounds_contains (pointBounds_contains 1) C)
    (mulBounds_contains L M)) (mulBounds_contains C P)) T
  have cmp : (low t a b:ℝ)≤((charge t a b).lo:ℝ) := by exact_mod_cast price_checked t a b
  apply cmp.trans
  have val := V.1
  change ((charge t a b).lo:ℝ)≤_ at val
  unfold tail
  cases a <;> cases b <;> norm_num [signQ,signR] at val ⊢ <;> linarith only [val]

private theorem cosine_bound (t : Fin 15) {z : ℝ} (hz : |z|≤H) : polynomial t z≤1-Real.cos (center t+z) := by
  have cub := DiskCovering.Energy.Analytic.TrigonometricCubic.cosine_error (center t) z
  have red := DiskCovering.Energy.Analytic.TrigonometricQuadratic.cubic_reduction H z hz
  have sn := (trig_sound t).2
  have hi : |Real.sin (center t)|≤(absUpper (ss t):ℝ) := by
    unfold absUpper
    push_cast
    exact abs_le.mpr ⟨by have l := sn.1; have m := le_max_left |((ss t).lo:ℝ)| |((ss t).hi:ℝ)|
                         linarith only [l,m,neg_le_abs ((ss t).lo:ℝ)],
                       sn.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have ec : Real.sin (center t)*(z^3-(3/4)*H^2*z)≤(absUpper (ss t):ℝ)*H^3/4 := by
    calc
      _ ≤ |Real.sin (center t)*(z^3-(3/4)*H^2*z)| := le_abs_self _
      _ = |Real.sin (center t)| * |z^3-(3/4)*H^2*z| := abs_mul _ _
      _ ≤ (absUpper (ss t):ℝ)*(H^3/4) := mul_le_mul hi red (abs_nonneg _) ((abs_nonneg _).trans hi)
      _ = _ := by ring
  have h4 := pow_le_pow_left₀ (abs_nonneg _) hz 4
  unfold polynomial tail
  dsimp only [DiskCovering.Energy.Analytic.TrigonometricCubic.cosine] at cub
  linarith only [(abs_le.mp cub).2,ec,h4]

theorem angle_price (t : Fin 15) (m : Fin 16→Bool) (y : Fin 16→ℝ) (hy : ∀ i,0≤y i) (sum : ∑ i,y i=1) :
    average y (fun a b => (low t (m a) (m b):ℝ)) ≤
      1-Real.cos (center t+∑ i,y i*(H*signR (m i))) := by
  let v := fun i => H*signR (m i)
  have absV (i : Fin 16) : |v i|≤H := by cases h : m i <;> simp [v,h,signR,abs_of_nonneg hp]
  let a := 1-Real.cos (center t)-tail t
  let b := Real.sin (center t)*(1-H^2/8)
  let c := Real.cos (center t)/2
  have bounds (i j) : (low t (m i) (m j):ℝ) ≤ polar v a b c i j := by
    dsimp [polar,v,a,b,c]
    linarith only [polar_bound t (m i) (m j)]
  have h := average_mono y hy _ _ bounds
  rw [polar_representation y v sum] at h
  have regroup : a+b*(∑ i, y i*v i)+c*(∑ i, y i*v i)^2 = polynomial t (∑ i, y i*v i) := by
    dsimp only [polynomial, a, b, c]
    ring
  exact h.trans (regroup.trans_le (cosine_bound t (phase_abs_le y v hy sum H absV)))

end
end DiskCovering.N29.Lower.B16.K9.Classification.SixteenNinePlain
