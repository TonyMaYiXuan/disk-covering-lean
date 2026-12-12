module

public import DiskCovering.N29.Lower.B16.WholeCubicData
public import DiskCovering.Energy.Analytic.CubicEnvelope
public import DiskCovering.Energy.Analytic.TrigonometricQuadratic
meta import DiskCovering.N29.Lower.B16.WholeCubicData
meta import DiskCovering.Energy.Analytic.CubicEnvelope

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.Cubic
open DiskCovering.N29.Lower.Classification (arcTurnCap)
open Exact.Interval K9.Classification.SixteenNinePlain
open scoped BigOperators
noncomputable section
def low (t:Fin 15) (a b c:Bool) : ℚ:=((floors.get t).get ⟨a.toNat+b.toNat+c.toNat,by cases a <;> cases b <;> cases c <;> decide⟩:ℚ)/denominator
def baseline (t:Fin 15) := 1-Real.cos (center t)+(Real.cos (center t)-(absUpper (cc t):ℝ))*H^4/192-H^5/120
def one (t:Fin 15):=Real.sin (center t)*H
def two (t:Fin 15):=Real.cos (center t)*(H^2/2-H^4/24)
def three (t:Fin 15):= -Real.sin (center t)*H^3/6
def charge (t:Fin 15) (a b c:Bool) : Bounds:=
  let p:=nonnegativePowBounds half
  let zero:=subBounds (addBounds (subBounds (pointBounds 1) (cc t))
    (scaleBounds (mulBounds (subBounds (cc t) (pointBounds (absUpper (cc t)))) (p 4)) (1/192))) (scaleBounds (p 5) (1/120))
  let t1:=mulBounds (ss t) half
  let t2:=mulBounds (cc t) (subBounds (scaleBounds (p 2) (1/2)) (scaleBounds (p 4) (1/24)))
  let t3:=scaleBounds (mulBounds (ss t) (p 3)) (-1/6)
  let A:=signQ a;let B:=signQ b;let C:=signQ c
  addBounds (addBounds (addBounds zero (scaleBounds t1 ((A+B+C)/3)))
    (scaleBounds t2 ((A*B+A*C+B*C)/3))) (scaleBounds t3 (A*B*C))
set_option maxHeartbeats 0 in
theorem guards : ∀ t a b c, low t a b c≤(charge t a b c).lo:=by native_decide

private theorem signed (b:Bool) : ((signQ b:ℚ):ℝ)=signR b:=by cases b <;> norm_num [signQ,signR]
theorem lower (t:Fin 15) (a b c:Bool) :
    (low t a b c:ℝ)≤baseline t+one t*(signR a+signR b+signR c)/3+
      two t*(signR a*signR b+signR a*signR c+signR b*signR c)/3+three t*(signR a*signR b*signR c) := by
  obtain ⟨cw,sw⟩:=trig_sound t
  have pw (n:ℕ) :=nonnegativePowBounds_contains (by norm_num [half,slack,DiskCovering.Energy.Analytic.GapSimplex.piLower,arcTurnCap]) half_sound n
  have z:=subBounds_contains (addBounds_contains (subBounds_contains (pointBounds_contains 1) cw)
    (scaleBounds_contains (mulBounds_contains (subBounds_contains cw (pointBounds_contains (absUpper (cc t)))) (pw 4)) (1/192)))
    (scaleBounds_contains (pw 5) (1/120))
  have A:=mulBounds_contains sw half_sound
  have B:=mulBounds_contains cw (subBounds_contains (scaleBounds_contains (pw 2) (1/2)) (scaleBounds_contains (pw 4) (1/24)))
  have C:=scaleBounds_contains (mulBounds_contains sw (pw 3)) (-1/6)
  have combo:=addBounds_contains (addBounds_contains (addBounds_contains z
    (scaleBounds_contains A ((signQ a+signQ b+signQ c)/3)))
    (scaleBounds_contains B ((signQ a*signQ b+signQ a*signQ c+signQ b*signQ c)/3)))
    (scaleBounds_contains C (signQ a*signQ b*signQ c))
  have valid : ((charge t a b c).lo:ℝ)≤_:=combo.1
  have floor : (low t a b c:ℝ)≤((charge t a b c).lo:ℝ):=by exact_mod_cast guards t a b c
  apply floor.trans
  convert valid using 1; dsimp only [baseline,one,two,three]; push_cast; simp only [signed]; ring

theorem scalar (t:Fin 15) {z:ℝ} (hz:|z|≤1) :
    baseline t+one t*z+two t*z^2+three t*z^3 ≤ 1-Real.cos (center t+H*z) := by
  let y:=z^4-z^2+1/8
  have red : |y|≤1/8:=by simpa [y] using DiskCovering.Energy.Analytic.TrigonometricQuadratic.quartic_reduction 1 z hz
  have c:=absUpper_sound (trig_sound t).1
  have product : Real.cos (center t)*y≤(absUpper (cc t):ℝ)*(1/8):=by
    calc
      _ ≤ |Real.cos (center t)*y|:=le_abs_self _
      _ = |Real.cos (center t)| * |y|:=abs_mul _ _
      _ ≤ _:=mul_le_mul c red (abs_nonneg _) ((abs_nonneg _).trans c)
  have top:=mul_le_mul_of_nonneg_right product (show (0:ℝ)≤H^4 by positivity)
  have h:|H*z|≤H:=by rw [abs_mul,abs_of_nonneg hp];exact mul_le_of_le_one_right hp hz
  have e:= (abs_le.mp (DiskCovering.Energy.Analytic.TrigonometricQuadratic.cosine_fourth_error (center t) (H*z))).2
  have remainder:=pow_le_pow_left₀ (abs_nonneg _) h 5
  dsimp only [y] at top
  dsimp only [DiskCovering.Energy.Analytic.TrigonometricQuadratic.cosineFourth] at e
  unfold baseline one two three;nlinarith only [e,remainder,top]

theorem angle (t:Fin 15) (m:Fin 16→Bool) {y:Fin 16→ℝ} (positive:∀ i,0≤y i) (total:∑ i,y i=1) :
    DiskCovering.Energy.Simplex.CubicSimplex.average y (fun i j k=>(low t (m i) (m j) (m k):ℝ))≤
      1-Real.cos (center t+∑ i,y i*(H*signR (m i))) := by
  let v:=fun i=>signR (m i)
  have radius (i:Fin 16):|v i|≤1:=by cases h:m i <;> norm_num [v,signR,h]
  have h:=DiskCovering.Energy.Analytic.CubicSimplex.phase_abs_le y v positive total 1 radius
  have bounds (i j k:Fin 16) : (low t (m i) (m j) (m k):ℝ)≤
      DiskCovering.Energy.Simplex.CubicSimplex.polar v (baseline t) (one t) (two t) (three t) i j k:=by
    unfold DiskCovering.Energy.Simplex.CubicSimplex.polar;dsimp only [v];linarith only [lower t (m i) (m j) (m k)]
  have avg:=DiskCovering.Energy.Simplex.CubicSimplex.average_mono y positive _ _ bounds
  rw [DiskCovering.Energy.Simplex.CubicSimplex.polar_representation y v total] at avg
  have eq:(∑ i,y i*(H*signR (m i)))=H*(∑ i,y i*v i):=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;dsimp [v];ring
  rw [eq];exact avg.trans (scalar t h)
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.Cubic
