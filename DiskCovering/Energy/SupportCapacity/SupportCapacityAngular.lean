module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityPrice
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

/-! Actual angular capacities and actual angular derivatives. The maximizer
criterion below is derived from concavity in the physical chord angle; it
does not assume that a stationary point is a global maximum. -/
namespace DiskCovering.Energy.SupportCapacity

noncomputable section

def Ecore (R b : ℝ) : ℝ := Real.arctan (Real.sin b/(R-Real.cos b))/Real.pi
def Jcore (X b : ℝ) : ℝ := Real.arcsin (Real.sin b/X)/Real.pi
def Eden (R b : ℝ) : ℝ := R^2-2*R*Real.cos b+1
def Jroot (X b : ℝ) : ℝ := Real.sqrt (X^2-(Real.sin b)^2)

def angularCapacity : PricedKind → ℝ → ℝ → ℝ
  | .E,T,u => Ecore (T-1) (Real.pi*u)
  | .J,T,u => Jcore (T-2) (Real.pi*u)

def angularFirst : PricedKind → ℝ → ℝ → ℝ
  | .E,T,u => ((T-1)*Real.cos (Real.pi*u)-1)/Eden (T-1) (Real.pi*u)
  | .J,T,u => Real.cos (Real.pi*u)/Jroot (T-2) (Real.pi*u)

def angularSecond : PricedKind → ℝ → ℝ → ℝ
  | .E,T,u => -(Real.pi*(T-1)*((T-1)^2-1)*Real.sin (Real.pi*u))/(Eden (T-1) (Real.pi*u))^2
  | .J,T,u => -(Real.pi*((T-2)^2-1)*Real.sin (Real.pi*u))/(Jroot (T-2) (Real.pi*u))^3

theorem Eden_identity (R b : ℝ) : Eden R b=(R-Real.cos b)^2+(Real.sin b)^2 := by
  unfold Eden
  nlinarith [Real.sin_sq_add_cos_sq b]

theorem Eden_pos {R b : ℝ} (hR : 1 < R) : 0 < Eden R b := by
  have hden : 0 < R-Real.cos b := by linarith [Real.cos_le_one b]
  rw [Eden_identity]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hden) (sq_nonneg _)

theorem J_radicand_pos {X b : ℝ} (hX : 1 < X) : 0 < X^2-(Real.sin b)^2 := by
  have hs := Real.sin_sq_add_cos_sq b
  have hp := mul_pos (sub_pos.mpr hX) (show 0 < X+1 by linarith)
  nlinarith [sq_nonneg (Real.cos b)]

theorem Jroot_pos {X b : ℝ} (hX : 1 < X) : 0 < Jroot X b :=
  Real.sqrt_pos.2 (J_radicand_pos hX)

theorem arctan_quotient_deriv {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasDerivAt (fun t => Real.arctan (f t/g t))
      ((f'*g x-f x*g')/((g x)^2+(f x)^2)) x := by
  have hs : 0 < (g x)^2+(f x)^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hg0) (sq_nonneg _)
  have ho : 0 < 1+(f x/g x)^2 := by positivity
  have h := (Real.hasDerivAt_arctan (f x/g x)).comp x (hf.div hg hg0)
  convert h using 1 <;> try rfl
  field_simp [hg0,hs.ne',ho.ne']

/-- Simultaneous variation of the radius coordinate and the phase. -/
theorem hasDerivAt_Ecore_comp {R b : ℝ → ℝ} {R' b' x : ℝ}
    (hR : HasDerivAt R R' x) (hb : HasDerivAt b b' x) (hR1 : 1 < R x) :
    HasDerivAt (fun t => Ecore (R t) (b t))
      (((R x*Real.cos (b x)-1)*b'-Real.sin (b x)*R')/(Real.pi*Eden (R x) (b x))) x := by
  have hden : R x-Real.cos (b x) ≠ 0 := by
    have h := Real.cos_le_one (b x)
    linarith
  have h := (arctan_quotient_deriv hb.sin (hR.sub hb.cos) hden).div_const Real.pi
  have hD := Eden_pos hR1 (b := b x)
  simp only [Pi.sub_apply] at h
  rw [← Eden_identity] at h
  convert h using 1 <;> try rfl
  field_simp [Real.pi_ne_zero,hD.ne']
  nlinarith [congrArg (fun q : ℝ => b'*q) (Real.sin_sq_add_cos_sq (b x))]

theorem J_arcsin_root {X b : ℝ} (hX : 1 < X) :
    Real.sqrt (1-(Real.sin b/X)^2)=Jroot X b/X := by
  have hX0 : 0 < X := by linarith
  have hq := Jroot_pos hX (b := b)
  have hq2 : (Jroot X b)^2=X^2-(Real.sin b)^2 := Real.sq_sqrt (J_radicand_pos hX).le
  have hid : 1-(Real.sin b/X)^2=(Jroot X b/X)^2 := by
    field_simp [hX0.ne']
    nlinarith
  rw [hid,Real.sqrt_sq_eq_abs,abs_of_pos (div_pos hq hX0)]

theorem hasDerivAt_Jcore_comp {X b : ℝ → ℝ} {X' b' x : ℝ}
    (hX : HasDerivAt X X' x) (hb : HasDerivAt b b' x) (hX1 : 1 < X x) :
    HasDerivAt (fun t => Jcore (X t) (b t))
      ((X x*Real.cos (b x)*b'-Real.sin (b x)*X')/
        (Real.pi*X x*Jroot (X x) (b x))) x := by
  have hX0 : 0 < X x := by linarith
  have hm : Real.sin (b x)/X x ≠ -1 := by
    intro h
    have hh := (div_eq_iff hX0.ne').mp h
    linarith [Real.neg_one_le_sin (b x)]
  have hp : Real.sin (b x)/X x ≠ 1 := by
    intro h
    have hh := (div_eq_iff hX0.ne').mp h
    linarith [Real.sin_le_one (b x)]
  have h := ((Real.hasDerivAt_arcsin hm hp).comp x (hb.sin.div hX hX0.ne')).div_const Real.pi
  have hq := Jroot_pos hX1 (b := b x)
  convert h using 1 <;> try rfl
  rw [J_arcsin_root hX1]
  field_simp [Real.pi_ne_zero,hX0.ne',hq.ne']

theorem hasDerivAt_angularCapacity (kind : PricedKind) {T : ℝ} (hT : 3 < T) (u : ℝ) :
    HasDerivAt (angularCapacity kind T) (angularFirst kind T u) u := by
  have hb : HasDerivAt (fun x : ℝ => Real.pi*x) Real.pi u := by
    simpa using (hasDerivAt_id u).const_mul Real.pi
  cases kind with
  | E =>
    have h := hasDerivAt_Ecore_comp (hasDerivAt_const u (T-1)) hb (by linarith)
    convert h using 1 <;> try rfl
    unfold angularFirst
    field_simp [Real.pi_ne_zero,(Eden_pos (show 1 < T-1 by linarith) (b := Real.pi*u)).ne']
    ring
  | J =>
    have h := hasDerivAt_Jcore_comp (hasDerivAt_const u (T-2)) hb (by linarith)
    convert h using 1 <;> try rfl
    unfold angularFirst
    field_simp [Real.pi_ne_zero,(show T-2 ≠ 0 by linarith),
      (Jroot_pos (show 1 < T-2 by linarith) (b := Real.pi*u)).ne']
    ring

theorem hasDerivAt_angularFirst (kind : PricedKind) {T : ℝ} (hT : 3 < T) (u : ℝ) :
    HasDerivAt (angularFirst kind T) (angularSecond kind T u) u := by
  have hb : HasDerivAt (fun x : ℝ => Real.pi*x) Real.pi u := by
    simpa using (hasDerivAt_id u).const_mul Real.pi
  cases kind with
  | E =>
    have hn := (hb.cos.const_mul (T-1)).sub_const 1
    have hd : HasDerivAt (fun x => Eden (T-1) (Real.pi*x))
        (2*Real.pi*(T-1)*Real.sin (Real.pi*u)) u := by
      convert ((hasDerivAt_const u ((T-1)^2)).sub
        (hb.cos.const_mul (2*(T-1)))).add_const 1 using 1 <;>
        first | rfl | ring
    have hD := Eden_pos (show 1 < T-1 by linarith) (b := Real.pi*u)
    convert hn.div hd hD.ne' using 1 <;> try rfl
    unfold angularSecond Eden
    field_simp [hD.ne']
    ring
  | J =>
    have hq := Jroot_pos (show 1 < T-2 by linarith) (b := Real.pi*u)
    have hq2 : (Jroot (T-2) (Real.pi*u))^2=(T-2)^2-(Real.sin (Real.pi*u))^2 :=
      Real.sq_sqrt (J_radicand_pos (show 1 < T-2 by linarith)).le
    have hd : HasDerivAt (fun x => Jroot (T-2) (Real.pi*x))
        (-Real.pi*Real.sin (Real.pi*u)*Real.cos (Real.pi*u)/Jroot (T-2) (Real.pi*u)) u := by
      have h := ((hasDerivAt_const u ((T-2)^2)).sub (hb.sin.pow 2)).sqrt
        (J_radicand_pos (show 1 < T-2 by linarith)).ne'
      convert h using 1 <;> first | rfl |
        (simp only [Pi.sub_apply,Pi.pow_apply]; unfold Jroot; ring)
    have hdiff : (Jroot (T-2) (Real.pi*u))^2-(Real.cos (Real.pi*u))^2=(T-2)^2-1 := by
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi*u)]
    have halg :
        ((-Real.sin (Real.pi*u)*Real.pi)*Jroot (T-2) (Real.pi*u)-
          Real.cos (Real.pi*u)*(-Real.pi*Real.sin (Real.pi*u)*Real.cos (Real.pi*u)/
            Jroot (T-2) (Real.pi*u)))/(Jroot (T-2) (Real.pi*u))^2 =
        -(Real.pi*((T-2)^2-1)*Real.sin (Real.pi*u))/(Jroot (T-2) (Real.pi*u))^3 := by
      calc
        _ = -(Real.pi*Real.sin (Real.pi*u)*
            ((Jroot (T-2) (Real.pi*u))^2-(Real.cos (Real.pi*u))^2))/
              (Jroot (T-2) (Real.pi*u))^3 := by
          field_simp [hq.ne']
          ring
        _ = _ := by rw [hdiff]; ring
    convert hb.cos.div hd hq.ne' using 1 <;> try rfl
    unfold angularSecond
    exact halg.symm

theorem angularCapacity_concaveOn (kind : PricedKind) {T : ℝ} (hT : 3 < T) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (1/2)) (angularCapacity kind T) := by
  have hcont : Continuous (angularCapacity kind T) :=
    continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_angularCapacity kind hT u).continuousAt)
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) hcont.continuousOn
    (fun u _ => (hasDerivAt_angularCapacity kind hT u).hasDerivWithinAt)
    (fun u _ => (hasDerivAt_angularFirst kind hT u).hasDerivWithinAt)
  intro u hu
  have hu' : 0 < u ∧ u < 1/2 := by simpa only [interior_Icc,Set.mem_Ioo] using hu
  have hs : 0 ≤ Real.sin (Real.pi*u) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hR : 0 < (T-1)^2-1 := by nlinarith
  have hX : 0 < (T-2)^2-1 := by nlinarith
  have hR0 : 0 < T-1 := by linarith
  have hq := Jroot_pos (show 1 < T-2 by linarith) (b := Real.pi*u)
  cases kind <;> unfold angularSecond <;> apply div_nonpos_of_nonpos_of_nonneg
  all_goals first | exact neg_nonpos.mpr (by positivity) | positivity

theorem angular_le_tangent (kind : PricedKind) {T u₀ u : ℝ} (hT : 3 < T)
    (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) (1/2)) (hu : u ∈ Set.Icc (0 : ℝ) (1/2)) :
    angularCapacity kind T u ≤ angularCapacity kind T u₀+angularFirst kind T u₀*(u-u₀) := by
  have hc := angularCapacity_concaveOn kind hT
  have hd := hasDerivAt_angularCapacity kind hT u₀
  by_cases hr : u₀ < u
  · have hs := hc.slope_le_of_hasDerivAt hu₀ hu hr hd
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr hr)).mp hs
    linarith
  · by_cases hl : u < u₀
    · have hs := hc.le_slope_of_hasDerivAt hu hu₀ hl hd
      rw [slope_def_field] at hs
      have hm := (le_div_iff₀ (sub_pos.mpr hl)).mp hs
      nlinarith
    · have heq : u=u₀ := le_antisymm (le_of_not_gt hr) (le_of_not_gt hl)
      simp [heq]

theorem angular_priced_maximum (kind : PricedKind) {T η u₀ : ℝ} (hT : 3 < T)
    (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) (1/2)) (hstation : angularFirst kind T u₀=η)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (1/2)) :
    angularCapacity kind T u-η*u ≤ angularCapacity kind T u₀-η*u₀ := by
  have h := angular_le_tangent kind hT hu₀ hu
  rw [hstation] at h
  nlinarith

end
end DiskCovering.Energy.SupportCapacity
