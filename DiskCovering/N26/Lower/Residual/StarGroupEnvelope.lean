module

public import DiskCovering.N26.Lower.Residual.StarGroupCircle

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.GroupCircle

open DiskCovering.Exact.Interval DiskCovering.N26.Lower.Residual.Star.Radical DiskCovering.N26.Lower.Residual.Star.Envelope Geometry.Circle.HarmonicCapEnvelope DiskCovering.N26.Lower.Residual.Star.Six Six.Pole
noncomputable section

def arccosWide (q : ℚ) : ℚ :=
  if q≥1 then 0 else if q < -1 then 4 else
    min (arccosUp q) (2*arccosUp (rootI (pointBounds ((1+q)/2))).lo)

theorem arccosWide_sound {q : ℚ} {u : ℝ} (lo : (q:ℝ)≤u) : Real.arccos u≤(arccosWide q:ℝ) := by
  unfold arccosWide
  split_ifs with hi bad
  · rw [Real.arccos_of_one_le ((show (1:ℝ)≤q by exact_mod_cast hi).trans lo)]; norm_num
  · norm_num; linarith only [Real.arccos_le_pi u,Real.pi_lt_four]
  · push_cast
    apply le_min (arccosUp_sound lo)
    apply (Real.antitone_arccos lo).trans
    let a := Real.arccos (q:ℝ)
    have qr0 : (-1:ℝ)≤q := by exact_mod_cast (le_of_not_gt bad)
    have qr1 : (q:ℝ)≤1 := by exact_mod_cast (le_of_not_ge hi)
    have a0 : 0≤a := Real.arccos_nonneg _
    have ap : a≤Real.pi := Real.arccos_le_pi _
    have apos := Real.cos_nonneg_of_mem_Icc
      (show a/2∈Set.Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith [Real.pi_pos])
    have cos2 : Real.cos (a/2)^2=((1+(q:ℝ))/2) := by
      have id := Real.cos_two_mul (a/2)
      rw [show 2*(a/2)=a by ring,show Real.cos a=(q:ℝ) from Real.cos_arccos qr0 qr1] at id
      nlinarith only [id,Real.sin_sq_add_cos_sq (a/2)]
    have rt := rootI_sound (pointBounds_contains ((1+q)/2))
    have bound : ((rootI (pointBounds ((1+q)/2))).lo:ℝ)≤Real.cos (a/2) := by
      have r := rt.1
      push_cast at r
      rw [←cos2,Real.sqrt_sq apos] at r
      exact r
    have op := arccosUp_sound bound
    rw [Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])] at op
    change a≤_; linarith only [op]

private theorem sc {a : Bounds} {x : ℝ} (h : Contains a x) (q : ℚ) :
    Contains (scaleBounds a q) (x*(q:ℝ)) := mulBounds_contains h (pointBounds_contains q)
private theorem sq {a : Bounds} {x : ℝ} (h : Contains a x) : Contains (productSquare a) (x^2) := by
  simpa only [productSquare,pow_two] using mulBounds_contains h h

def wideU (s : Bounds) : Bounds :=
  mulBounds (subBounds (productSquare s) (pointBounds 8)) (scaleBounds (reciprocal s) (1/2))

def wideAt (β γ : ℚ) (t s : Bounds) (p : DiskCovering.N26.Lower.Residual.Star.Six.Pole) : ℚ :=
  let u := wideU s
  let w := p.projection t s
  let root := rootI (subBounds (pointBounds 1) (productSquare u))
  let body := addBounds (scaleBounds w β) (scaleBounds
    (mulBounds u (subBounds (productSquare w) (scaleBounds (p.box t s) (1/2)))) (2*γ))
  arccosWide u.lo+(mulBounds root body).hi

theorem wideAt_sound (β γ : ℚ) {t s : Bounds} {T S : ℝ} (ht : Contains t T)
    (hs : Contains s S) (sp : 0<s.lo) (p : DiskCovering.N26.Lower.Residual.Star.Six.Pole) :
    wideMass (β:ℝ) (γ:ℝ) T S (p.squared T S)≤(wideAt β γ t s p:ℝ) := by
  have u : Contains (wideU s) (wideCos S) := by
    have v := mulBounds_contains (subBounds_contains (sq hs) (pointBounds_contains 8))
      (sc (reciprocal_sound sp hs) (1/2))
    unfold wideU
    convert v using 1
    unfold wideCos
    push_cast
    ring
  have y := p.box_sound ht hs
  have w := p.projection_sound ht hs sp
  have rt := rootI_sound (subBounds_contains (pointBounds_contains 1) (sq u))
  have bd := addBounds_contains (sc w β) (sc (mulBounds_contains u (subBounds_contains (sq w) (sc y (1/2)))) (2*γ))
  have v := (mulBounds_contains rt bd).2
  have a := arccosWide_sound u.1
  unfold wideMass wideAt
  push_cast at v ⊢
  convert add_le_add a v using 1; ring

/-- For a cap wider than a semicircle the quadratic in the squared
eccentricity is concave. Its slope stays nonnegative on the physical
owner domain. This is where the sign of the first harmonic matters. -/
theorem endpoints {β γ t s lo hi y c : ℝ} (hp : 0<s) (hβ : β≤0) (hγ : 0≤γ)
    (hy : y∈Set.Icc lo hi) (rad : hi≤t^2)
    (low : wideMass β γ t s lo≤c) (high : wideMass β γ t s hi≤c) :
    wideMass β γ t s y≤c := by
  let u := wideCos s
  let v := Real.sqrt (1-u^2)
  let A := v*γ*u/(2*s^2)
  let D := v*(-β/(2*s)-γ*u*t^2/s^2)
  let F := wideMass β γ t s 0
  have form (z : ℝ) : wideMass β γ t s z=A*z^2+D*z+F := by
    dsimp [A,D,F,wideMass,u,v]
    field_simp [hp.ne']; ring
  by_cases pos : 0≤u
  · rw [form] at low high ⊢
    apply quadratic_le_of_endpoints (a:=A) _ hy low high
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hγ) pos) (by positivity)
  · apply le_trans _ high
    have eq : wideMass β γ t s hi-wideMass β γ t s y=
        v*(hi-y)*(-β/(2*s)+γ*u*(hi+y-2*t^2)/(2*s^2)) := by
      rw [form,form]; dsimp [A,D]; field_simp [hp.ne']; ring
    have inside : 0≤γ*u*(hi+y-2*t^2) := mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hγ (le_of_not_ge pos)) (by linarith only [rad,hy.2])
    have nonnegV : 0≤v := Real.sqrt_nonneg (1-u^2)
    have val : 0≤v*(hi-y)*(-β/(2*s)+γ*u*(hi+y-2*t^2)/(2*s^2)) :=
      mul_nonneg (mul_nonneg nonnegV (sub_nonneg.mpr hy.2))
        (add_nonneg (div_nonneg (neg_nonneg.mpr hβ) (by positivity)) (div_nonneg inside (by positivity)))
    linarith only [eq,val]

def wideCell (β γ xl xh : ℚ) (t : Bounds) (v l h : ℚ) : Bool :=
  let s : Bounds := ⟨l,h⟩
  let gap := productSquare (subBounds t s)
  decide (0<l ∧ wideAt β γ t s (.fixed xh)≤v ∧
    (xl^2<gap.lo ∨ wideAt β γ t s (.fixed xl)≤v) ∧ (gap.hi<xl^2 ∨ wideAt β γ t s .tangent≤v))

def wideCheck (β γ xl xh : ℚ) (t : Bounds) (v : ℚ) : Bool :=
  smallTree (wideCell β γ xl xh t v) 21 (t.lo-xh) (min 4 (t.hi+xh))

theorem wideCheck_sound {β γ xl xh v : ℚ} {t : Bounds} (hb : β≤0) (hc : 0≤γ) (xl0 : 0≤xl)
    (ck : wideCheck β γ xl xh t v=true) {T S X : ℝ} (ht : Contains t T)
    (hx : X∈Set.Icc (xl:ℝ) (xh:ℝ)) (xT : (xh:ℝ)≤T) (triangle : |T-S|≤X)
    (far : 2<S) (v0 : 0≤v) : wideMass (β:ℝ) (γ:ℝ) T S (X^2)≤(v:ℝ) := by
  have px : (0:ℝ)≤xl := by exact_mod_cast xl0
  have pos := px.trans hx.1
  have pS : 0<S := by linarith
  by_cases too : 4≤S
  · have u : 1≤wideCos S := by
      apply (le_div_iff₀ (by positivity : 0<2*S)).2
      nlinarith only [too,mul_nonneg (sub_nonneg.mpr too) (by linarith : 0≤S+2)]
    have rt : Real.sqrt (1-(wideCos S)^2)=0 := Real.sqrt_eq_zero_of_nonpos
      (by nlinarith only [mul_self_le_mul_self zero_le_one u])
    simpa only [wideMass,Real.arccos_of_one_le u,rt,zero_mul,add_zero] using (show (0:ℝ)≤v by exact_mod_cast v0)
  have hs : Contains ⟨t.lo-xh,min 4 (t.hi+xh)⟩ S := by
    obtain ⟨lower,upper⟩ := abs_le.mp triangle
    constructor <;> dsimp <;> push_cast
    · linarith only [ht.1,upper,hx.2]
    · exact le_min (le_of_not_ge too) (by linarith only [ht.2,lower,hx.2])
  refine (smallTree_sound (P:=fun u => u=S → wideMass (β:ℝ) (γ:ℝ) T u (X^2)≤(v:ℝ)) ?_ ck hs) rfl
  intro l h ok u hu eq
  subst u
  obtain ⟨sp,high,low,tan⟩ := of_decide_eq_true ok
  have gap := sq (subBounds_contains ht hu)
  have dom : X^2∈Set.Icc (max ((xl:ℝ)^2) ((T-S)^2)) ((xh:ℝ)^2) :=
    ⟨max_le (by nlinarith only [mul_self_le_mul_self px hx.1])
      (by nlinarith only [sq_abs (T-S),mul_self_le_mul_self (abs_nonneg _) triangle]),
      by nlinarith only [mul_self_le_mul_self pos hx.2]⟩
  apply endpoints pS (by exact_mod_cast hb) (by exact_mod_cast hc) dom
    (by nlinarith only [mul_self_le_mul_self (pos.trans hx.2) xT])
  · by_cases comp : (xl:ℝ)^2≤(T-S)^2
    · rw [max_eq_right comp]
      rcases tan with bad|lim
      · have e : ((productSquare (subBounds t ⟨l,h⟩)).hi:ℝ)<(xl:ℝ)^2 := by exact_mod_cast bad
        linarith only [gap.2,comp,e]
      · exact (wideAt_sound β γ ht hu sp .tangent).trans (by exact_mod_cast lim)
    · rw [max_eq_left (le_of_not_ge comp)]
      rcases low with bad|lim
      · have e : (xl:ℝ)^2<((productSquare (subBounds t ⟨l,h⟩)).lo:ℝ) := by exact_mod_cast bad
        linarith only [gap.1,le_of_not_ge comp,e]
      · exact (wideAt_sound β γ ht hu sp (.fixed xl)).trans (by exact_mod_cast lim)
  · exact (wideAt_sound β γ ht hu sp (.fixed xh)).trans (by exact_mod_cast high)

end
end DiskCovering.N26.Lower.Residual.Star.GroupCircle
