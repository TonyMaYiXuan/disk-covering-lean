module

public import DiskCovering.N24.Lower.Candidate.Bernstein.Polar
meta import DiskCovering.N24.Lower.Candidate.Bernstein.Polar

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.Bernstein
open scoped BigOperators
open Exact.Interval DiskCovering.Energy.Simplex.QuinticSimplex

def uScale : ℚ := 10^10
def tScale : ℚ := 10^8

def trigBox (x : ℚ) (cosine : Bool) : Bounds :=
  let b := if cosine then Exact.Interval.RationalTrig.cosRadianBounds x else Exact.Interval.RationalTrig.sinRadianBounds x
  ⟨b.1,b.2⟩

def centerBox (m : HessianMode) (a : ℚ) (cosine : Bool) : Bounds :=
  scaleBounds (trigBox (rationalAngle m) cosine)
    ((if cosine then a else -a)*((-1:ℚ)^twiceMean m))

def coeffClose (n : Int) (b : Bounds) : Prop :=
  (n:ℚ)/uScale-1/uScale ≤ b.lo ∧ b.hi ≤ (n:ℚ)/uScale+1/uScale
instance (n : Int) (b : Bounds) : Decidable (coeffClose n b) := by unfold coeffClose; infer_instance

def roundedCheck (m : HessianMode) (a : ℚ) (r : Rounded) : Bool := decide (
  coeffClose r.cosine (centerBox m a true) ∧ coeffClose r.sine (centerBox m a false) ∧
  |a| * (widthBox m.phase.amplitude).hi^6/720 ≤ (r.error:ℚ)/uScale)

def deltaQ (r : Rounded) : ℚ := 4/uScale+((r.cosine.natAbs:ℚ)+r.sine.natAbs)/(uScale*tScale)

def frequencyNorm (m : HessianMode) : ℚ := ∑ d : Direction, (projected m d:ℚ)^2

def modeChecks : Bool := hModes.all (fun m => roundedCheck m (-coeff m) m.value)

def boundH : ℚ := (hModes.map (fun m => deltaQ m.value * frequencyNorm m)).sum

def scalarRows := scalarFrequencyRows.zip source.scalar.toList

def scalarChecks : Bool := scalarRows.all (fun p =>
  (List.finRange 90).all (fun e => roundedCheck p.1 (rodCoeff p.1 e) (p.2.rods.getD e.val ⟨0,0,0⟩)))

def boundX (e : Rod) : ℚ :=
  (scalarRows.map (fun p => deltaQ (p.2.rods.getD e.val ⟨0,0,0⟩))).sum

set_option maxRecDepth 16000 in
theorem checked_rounded : modeChecks=true ∧ scalarChecks=true := by native_decide

theorem checked_budgets : boundH≤4/100000 ∧ (∀ e : Rod, boundX e≤1/1000000) := by native_decide

noncomputable section

private theorem center_contains (m : HessianMode) (hm : m∈hModes) (a : ℚ) :
    Contains (centerBox m a true) ((a:ℝ)*Real.cos (angleCenter m)) ∧
    Contains (centerBox m a false) (-(a:ℝ)*Real.sin (angleCenter m)) := by
  have hx := (correct_of_mem hm).2.1
  have hc : Contains (trigBox (rationalAngle m) true) (Real.cos (rationalAngle m : ℝ)) :=
    Exact.Interval.RationalTrig.cosRadian_enclosed _ hx
  have hs : Contains (trigBox (rationalAngle m) false) (Real.sin (rationalAngle m : ℝ)) :=
    Exact.Interval.RationalTrig.sinRadian_enclosed _ hx
  have c := scaleBounds_contains hc (a*((-1:ℚ)^twiceMean m))
  have s := scaleBounds_contains hs (-a*((-1:ℚ)^twiceMean m))
  refine ⟨?_, ?_⟩
  · rw [angleCenter, Real.cos_add_int_mul_pi]
    simp only [centerBox, ite_true]
    push_cast at c
    convert c using 1
    ring
  · rw [angleCenter, Real.sin_add_int_mul_pi]
    simp only [centerBox, Bool.false_eq_true, ite_false]
    push_cast at s
    convert s using 1
    ring

private theorem coeff_close_real {n : Int} {b : Bounds} {x : ℝ} (c : coeffClose n b) (hx : Contains b x) :
    |(n:ℝ)/10^10-x| ≤ 1/10^10 := by
  have scale : (uScale : ℝ) = 10^10 := by norm_num [uScale]
  have l := (Rat.cast_le (K := ℝ)).mpr c.1
  have u := (Rat.cast_le (K := ℝ)).mpr c.2
  push_cast at l u
  rw [scale] at l u
  exact abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem remainder_sound {m : HessianMode} (_hm : m∈hModes) {a : ℚ} {r : Rounded}
    (h : roundedCheck m a r=true) :
    |(a:ℝ)| * (halfWidth m.phase)^6/720 ≤ (r.error:ℝ)/10^10 := by
  have hi := (width_sound m.phase).2
  have h0 : 0≤halfWidth m.phase := by unfold halfWidth; positivity [DiskCovering.N24.Lower.Candidate.GapChart.deficit_pos]
  unfold roundedCheck at h
  have upper := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h).2.2
  have scale : (uScale : ℝ) = 10^10 := by norm_num [uScale]
  push_cast at upper
  rw [scale] at upper
  have hpow := pow_le_pow_left₀ h0 hi 6
  linarith [mul_le_mul_of_nonneg_left hpow (abs_nonneg (a:ℝ))]

def roundedValue (r : Rounded) (cs : Int × Int) : ℝ :=
  ((r.cosine:ℝ)*cs.1+(r.sine:ℝ)*cs.2)/10^18

theorem polar_error {m : HessianMode} (hm : m∈hModes) {a : ℚ} {r : Rounded}
    (ok : roundedCheck m a r=true) (i j k l n : Anchor) :
    let β := tuple i j k l n
    let c := angleCenter m
    |roundedValue r (trigAt source β m.phase) -
      polar5 (offset m.phase) ((a:ℝ)*Real.cos c) (-(a:ℝ)*Real.sin c)
        (-(a:ℝ)*Real.cos c/2) ((a:ℝ)*Real.sin c/6) ((a:ℝ)*Real.cos c/24)
        (-(a:ℝ)*Real.sin c/120) i j k l n| ≤ (deltaQ r:ℝ) := by
  let β := tuple i j k l n
  let t := trigAt source β m.phase
  let u := pattern m.phase β
  let R := halfWidth m.phase
  let c := angleCenter m
  have hc := center_contains m hm a
  have hz := of_decide_eq_true ok
  have eC := coeff_close_real hz.1 hc.1
  have eS := coeff_close_real hz.2.1 hc.2
  obtain ⟨⟨tC,pC⟩,⟨tS,pS⟩⟩ := trig_error m hm β
  dsimp only at *
  rw [polar_identity]
  have term (v t p w : ℝ) (h₁ : |t-p|≤1/10^8) (h₂ : |v-w|≤1/10^10)
      (h₃ : |p|≤2) : |v*t-w*p| ≤ |v|/10^8+2/10^10 := by
    rw [show v*t-w*p=v*(t-p)+(v-w)*p by ring]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul,abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left h₁ (abs_nonneg v),
        mul_le_mul h₂ h₃ (abs_nonneg p) (by norm_num : (0:ℝ)≤1/10^10)])
  have a₁ := term ((r.cosine:ℝ)/10^10) ((t.1:ℝ)/10^8) (cosPolar R u)
    ((a:ℝ)*Real.cos c) tC eC pC
  have a₂ := term ((r.sine:ℝ)/10^10) ((t.2:ℝ)/10^8) (sinPolar R u)
    (-(a:ℝ)*Real.sin c) tS eS pS
  have out := (abs_add_le _ _).trans (add_le_add a₁ a₂)
  convert out using 1 <;>
    simp [roundedValue,deltaQ,uScale,tScale,t,u,R,c,β,abs_div,Nat.cast_natAbs,Int.cast_abs] <;> ring_nf

theorem averaged_error {m : HessianMode} (hm : m∈hModes) {a : ℚ} {r : Rounded}
    (ok : roundedCheck m a r=true) (x : Anchor → ℝ) (hx : ∀ i,0≤x i) (hs : ∑ i,x i=1) :
    |(a:ℝ)*Real.cos (angleCenter m+∑ i,x i*offset m.phase i) -
      average5 x (fun i j k l n => roundedValue r (trigAt source (tuple i j k l n) m.phase))| ≤
      (r.error:ℝ)/10^10+(deltaQ r:ℝ) :=
  (cosine5_envelope_error x (offset m.phase) hx hs _ _ _ _ (offset_bound m.phase) _
    (polar_error hm ok)).trans (add_le_add_left (remainder_sound hm ok) _)

end
end DiskCovering.N24.Lower.Candidate.Bernstein
