module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityEnvelope

@[expose] public section

/-! Actual capacities in normalized chord length ℓ∈[0,2]. E is concave in
length and J is convex in length. These facts are distinct from concavity
of the angle-price envelopes; no concavity of a length-price envelope in
the responsibility arc is asserted. -/
namespace DiskCovering.Energy.SupportCapacity

noncomputable section

def lengthRoot (ℓ : ℝ) : ℝ := Real.sqrt (1-(ℓ/2)^2)

def lengthCapacity : PricedKind → ℝ → ℝ → ℝ
  | .E,T,ℓ => Real.arctan ((ℓ/2)/(T-1-lengthRoot ℓ))/Real.pi
  | .J,T,ℓ => Real.arcsin ((ℓ/2)/(T-2))/Real.pi

def lengthDen (T ℓ : ℝ) : ℝ := (T-1)^2-2*(T-1)*lengthRoot ℓ+1
def lengthEFirst (T ℓ : ℝ) : ℝ :=
  ((T-1)*lengthRoot ℓ-1)/(2*Real.pi*lengthRoot ℓ*lengthDen T ℓ)
def lengthESecond (T ℓ : ℝ) : ℝ :=
  -ℓ*(2*((T-1)*lengthRoot ℓ-1)^2+(T-1)^2-1)/
    (8*Real.pi*(lengthRoot ℓ)^3*(lengthDen T ℓ)^2)

def lengthJRoot (T ℓ : ℝ) : ℝ := Real.sqrt ((2*(T-2))^2-ℓ^2)
def lengthJFirst (T ℓ : ℝ) : ℝ := 1/(Real.pi*lengthJRoot T ℓ)
def lengthJSecond (T ℓ : ℝ) : ℝ := ℓ/(Real.pi*(lengthJRoot T ℓ)^3)

theorem lengthRoot_le_one (ℓ : ℝ) : lengthRoot ℓ ≤ 1 := by
  have h := Real.sqrt_le_sqrt (show 1-(ℓ/2)^2 ≤ 1 by nlinarith [sq_nonneg (ℓ/2)])
  simpa [lengthRoot] using h

theorem lengthRoot_sq {ℓ : ℝ} (hℓ : ℓ ∈ Set.Icc (0 : ℝ) 2) :
    (lengthRoot ℓ)^2=1-(ℓ/2)^2 := by
  have hrad : 0 ≤ 1-(ℓ/2)^2 := by nlinarith [hℓ.1,hℓ.2]
  exact Real.sq_sqrt hrad

theorem lengthRoot_pos {ℓ : ℝ} (hℓ : ℓ ∈ Set.Ico (0 : ℝ) 2) : 0 < lengthRoot ℓ := by
  have hp := mul_pos (show 0 < 2-ℓ by linarith [hℓ.2]) (show 0 < 2+ℓ by linarith [hℓ.1])
  exact Real.sqrt_pos.2 (by nlinarith)

theorem lengthDen_identity {T ℓ : ℝ} (hℓ : ℓ ∈ Set.Icc (0 : ℝ) 2) :
    lengthDen T ℓ=(T-1-lengthRoot ℓ)^2+(ℓ/2)^2 := by
  unfold lengthDen
  nlinarith [lengthRoot_sq hℓ]

theorem lengthDen_pos {T ℓ : ℝ} (hT : 3 < T) (hℓ : ℓ ∈ Set.Icc (0 : ℝ) 2) :
    0 < lengthDen T ℓ := by
  have hd : 0 < T-1-lengthRoot ℓ := by linarith [lengthRoot_le_one ℓ]
  rw [lengthDen_identity hℓ]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (sq_nonneg _)

theorem lengthCapacity_eq_chord (kind : PricedKind) (T : ℝ) {ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Icc (0 : ℝ) 2) :
    lengthCapacity kind T ℓ=angularCapacity kind T (Real.arcsin (ℓ/2)/Real.pi) := by
  have harg : Real.pi*(Real.arcsin (ℓ/2)/Real.pi)=Real.arcsin (ℓ/2) := by
    field_simp [Real.pi_ne_zero]
  have hlo : -1 ≤ ℓ/2 := by linarith [hℓ.1]
  have hhi : ℓ/2 ≤ 1 := by linarith [hℓ.2]
  cases kind <;> simp [lengthCapacity,angularCapacity,Ecore,Jcore,harg,
    Real.sin_arcsin hlo hhi,Real.cos_arcsin,lengthRoot]

theorem lengthCapacity_at_chord (kind : PricedKind) (T : ℝ) {u : ℝ}
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    lengthCapacity kind T (2*Real.sin (Real.pi*u))=angularCapacity kind T u := by
  have hs0 : 0≤Real.sin (Real.pi*u) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by nlinarith [hu.1,Real.pi_pos]) (by nlinarith [hu.2,Real.pi_pos])
  have hℓ : 2*Real.sin (Real.pi*u)∈Set.Icc (0 : ℝ) 2 :=
    ⟨by positivity,by linarith [Real.sin_le_one (Real.pi*u)]⟩
  rw [lengthCapacity_eq_chord kind T hℓ]
  have hphase : Real.arcsin ((2*Real.sin (Real.pi*u))/2)/Real.pi=u := by
    rw [show (2*Real.sin (Real.pi*u))/2=Real.sin (Real.pi*u) by ring,
      Real.arcsin_sin (by nlinarith [hu.1,Real.pi_pos] : -(Real.pi/2)≤Real.pi*u)
        (by nlinarith [hu.2,Real.pi_pos] : Real.pi*u≤Real.pi/2)]
    field_simp [Real.pi_ne_zero]
  rw [hphase]

theorem hasDerivAt_lengthRoot {ℓ : ℝ} (hℓ : ℓ ∈ Set.Ico (0 : ℝ) 2) :
    HasDerivAt lengthRoot (-ℓ/(4*lengthRoot ℓ)) ℓ := by
  have hrad : 0 < 1-(ℓ/2)^2 := Real.sqrt_pos.1 (lengthRoot_pos hℓ)
  have h := ((hasDerivAt_const ℓ (1 : ℝ)).sub
    (((hasDerivAt_id ℓ).div_const 2).pow 2)).sqrt hrad.ne'
  convert h using 1 <;> first | rfl | (dsimp [lengthRoot]; ring)

theorem hasDerivAt_lengthE {T ℓ : ℝ} (hT : 3 < T)
    (hℓ : ℓ ∈ Set.Ico (0 : ℝ) 2) :
    HasDerivAt (lengthCapacity .E T) (lengthEFirst T ℓ) ℓ := by
  have hh := lengthRoot_pos hℓ
  have hD := lengthDen_pos hT ⟨hℓ.1,hℓ.2.le⟩
  have hd : T-1-lengthRoot ℓ ≠ 0 := by linarith [lengthRoot_le_one ℓ]
  have h := (arctan_quotient_deriv ((hasDerivAt_id ℓ).div_const 2)
    ((hasDerivAt_const ℓ (T-1)).sub (hasDerivAt_lengthRoot hℓ)) hd).div_const Real.pi
  have hnum : (1/2 : ℝ)*(T-1-lengthRoot ℓ)-(ℓ/2)*(0-(-ℓ/(4*lengthRoot ℓ))) =
      ((T-1)*lengthRoot ℓ-1)/(2*lengthRoot ℓ) := by
    field_simp [hh.ne']
    nlinarith [lengthRoot_sq ⟨hℓ.1,hℓ.2.le⟩]
  change HasDerivAt (lengthCapacity .E T)
    (((1/2)*(T-1-lengthRoot ℓ)-(ℓ/2)*(0-(-ℓ/(4*lengthRoot ℓ)))) /
      ((T-1-lengthRoot ℓ)^2+(ℓ/2)^2)/Real.pi) ℓ at h
  rw [hnum,← lengthDen_identity ⟨hℓ.1,hℓ.2.le⟩] at h
  have heq : ((T-1)*lengthRoot ℓ-1)/(2*lengthRoot ℓ)/lengthDen T ℓ/Real.pi =
      lengthEFirst T ℓ := by
    unfold lengthEFirst
    field_simp [hh.ne',hD.ne',Real.pi_ne_zero]
  rw [heq] at h
  exact h

theorem hasDerivAt_lengthEFirst {T ℓ : ℝ} (hT : 3 < T)
    (hℓ : ℓ ∈ Set.Ico (0 : ℝ) 2) :
    HasDerivAt (lengthEFirst T) (lengthESecond T ℓ) ℓ := by
  have hh := lengthRoot_pos hℓ
  have hD := lengthDen_pos hT ⟨hℓ.1,hℓ.2.le⟩
  have hroot := hasDerivAt_lengthRoot hℓ
  have hn := (hroot.const_mul (T-1)).sub_const 1
  have hd : HasDerivAt (lengthDen T) ((T-1)*ℓ/(2*lengthRoot ℓ)) ℓ := by
    convert ((hasDerivAt_const ℓ ((T-1)^2)).sub
      (hroot.const_mul (2*(T-1)))).add_const 1 using 1 <;>
      first | rfl | ring
  have hden := (hroot.mul hd).const_mul (2*Real.pi)
  have h := hn.div hden (by positivity : 2*Real.pi*(lengthRoot ℓ*lengthDen T ℓ) ≠ 0)
  have hfun : ((fun x : ℝ => (T-1)*lengthRoot x-1) /
      (fun x : ℝ => 2*Real.pi*(lengthRoot * lengthDen T) x)) = lengthEFirst T := by
    funext x
    simp only [Pi.div_apply,Pi.mul_apply,lengthEFirst,mul_assoc]
  rw [hfun] at h
  simp only [Pi.mul_apply] at h
  have hder : lengthESecond T ℓ =
      ((T-1)*(-ℓ/(4*lengthRoot ℓ))*(2*Real.pi*(lengthRoot ℓ*lengthDen T ℓ))-
        ((T-1)*lengthRoot ℓ-1)*(2*Real.pi*
          (-ℓ/(4*lengthRoot ℓ)*lengthDen T ℓ+
            lengthRoot ℓ*((T-1)*ℓ/(2*lengthRoot ℓ))))) /
      (2*Real.pi*(lengthRoot ℓ*lengthDen T ℓ))^2 := by
    unfold lengthESecond lengthDen
    have hDne : (T-1)^2-2*(T-1)*lengthRoot ℓ+1 ≠ 0 := hD.ne'
    field_simp [hh.ne',hDne,Real.pi_ne_zero]
    ring
  rw [← hder] at h
  exact h

theorem continuous_lengthE {T : ℝ} (hT : 3 < T) : Continuous (lengthCapacity .E T) := by
  have hroot : Continuous lengthRoot := by fun_prop [lengthRoot]
  have hden : ∀ ℓ : ℝ, T-1-lengthRoot ℓ ≠ 0 := by
    intro ℓ
    linarith [lengthRoot_le_one ℓ]
  exact (Real.continuous_arctan.comp
    ((continuous_id.div_const 2).div (continuous_const.sub hroot) hden)).div_const Real.pi

theorem lengthE_concaveOn {T : ℝ} (hT : 3 < T) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 2) (lengthCapacity .E T) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (continuous_lengthE hT).continuousOn
    (fun ℓ hℓ => (hasDerivAt_lengthE hT (by
      have hi : ℓ ∈ Set.Ioo (0 : ℝ) 2 := by simpa only [interior_Icc] using hℓ
      exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
    (fun ℓ hℓ => (hasDerivAt_lengthEFirst hT (by
      have hi : ℓ ∈ Set.Ioo (0 : ℝ) 2 := by simpa only [interior_Icc] using hℓ
      exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
  intro ℓ hℓ
  have hi : ℓ ∈ Set.Ioo (0 : ℝ) 2 := by simpa only [interior_Icc] using hℓ
  have hh := lengthRoot_pos ⟨hi.1.le,hi.2⟩
  have hR : 0 < (T-1)^2-1 := by nlinarith
  have hnum : 0 ≤ 2*((T-1)*lengthRoot ℓ-1)^2+(T-1)^2-1 := by
    nlinarith [sq_nonneg ((T-1)*lengthRoot ℓ-1)]
  unfold lengthESecond
  apply div_nonpos_of_nonpos_of_nonneg
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hi.1.le) hnum
  · positivity

theorem lengthE_le_tangent {T ℓ₀ ℓ : ℝ} (hT : 3 < T)
    (hℓ₀ : ℓ₀ ∈ Set.Ico (0 : ℝ) 2) (hℓ : ℓ ∈ Set.Icc (0 : ℝ) 2) :
    lengthCapacity .E T ℓ ≤ lengthCapacity .E T ℓ₀+lengthEFirst T ℓ₀*(ℓ-ℓ₀) := by
  have hc := lengthE_concaveOn hT
  have hd := hasDerivAt_lengthE hT hℓ₀
  have hℓ₀' : ℓ₀ ∈ Set.Icc (0 : ℝ) 2 := ⟨hℓ₀.1,hℓ₀.2.le⟩
  by_cases hr : ℓ₀ < ℓ
  · have hs := hc.slope_le_of_hasDerivAt hℓ₀' hℓ hr hd
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr hr)).mp hs
    linarith
  · by_cases hl : ℓ < ℓ₀
    · have hs := hc.le_slope_of_hasDerivAt hℓ hℓ₀' hl hd
      rw [slope_def_field] at hs
      have hm := (le_div_iff₀ (sub_pos.mpr hl)).mp hs
      nlinarith
    · have heq : ℓ=ℓ₀ := le_antisymm (le_of_not_gt hr) (le_of_not_gt hl)
      simp [heq]

theorem lengthE_antitone_radius {T₀ T ℓ : ℝ} (hT₀ : 3 < T₀) (hT : T₀ ≤ T)
    (hℓ : ℓ ∈ Set.Icc (0 : ℝ) 2) : lengthCapacity .E T ℓ ≤ lengthCapacity .E T₀ ℓ := by
  have hden : 0 < T₀-1-lengthRoot ℓ := by linarith [lengthRoot_le_one ℓ]
  have hratio := div_le_div_of_nonneg_left (show 0 ≤ ℓ/2 by linarith [hℓ.1])
    hden (show T₀-1-lengthRoot ℓ ≤ T-1-lengthRoot ℓ by linarith)
  exact div_le_div_of_nonneg_right (Real.arctan_mono hratio) Real.pi_pos.le

theorem radialT_monotoneOn {r : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1) :
    MonotoneOn (radialT r) (physicalDomain r) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (continuous_radialT r).continuousOn
    (fun a ha => (hasDerivAt_radialT hr.ne' (by
      have hi : a ∈ Set.Ioo 0 (maxArc r) := by
        simpa only [physicalDomain,interior_Icc] using ha
      exact radicand_pos hr hbound hi.1.le hi.2)).hasDerivWithinAt)
  intro a ha
  have hi : a ∈ Set.Ioo 0 (maxArc r) := by
    simpa only [physicalDomain,interior_Icc] using ha
  exact (radial_interior hr hbound hi).2.2.le

theorem lengthE_le_profile {T ℓ : ℝ} (hT : 3 < T) (hℓ : ℓ ∈ Set.Icc (0 : ℝ) 2) :
    lengthCapacity .E T ℓ ≤ profile 1 1 T := by
  have hℓ0 := hℓ.1
  let R : ℝ := T-1
  let w : ℝ := Real.sqrt (R^2-1)
  have hR : 1 < R := by dsimp [R]; linarith
  have hR0 : 0 < R := by linarith
  have hw : 0 < w := Real.sqrt_pos.2 (by nlinarith)
  have hw2 : w^2=R^2-1 := Real.sq_sqrt (by nlinarith)
  have hh := lengthRoot_sq hℓ
  have hd : 0 < R-lengthRoot ℓ := by linarith [lengthRoot_le_one ℓ]
  have hid : (R-lengthRoot ℓ)^2-((ℓ/2)*w)^2=(R*lengthRoot ℓ-1)^2 := by
    rw [mul_pow,hw2]
    nlinarith [congrArg (fun z : ℝ => R^2*z) hh]
  have hsq : ((ℓ/2)*w)^2 ≤ (R-lengthRoot ℓ)^2 := by
    nlinarith [sq_nonneg (R*lengthRoot ℓ-1)]
  have hmul : (ℓ/2)*w ≤ R-lengthRoot ℓ :=
    nonneg_le_of_sq_le (by positivity) hd.le hsq
  have hratio : (ℓ/2)/(R-lengthRoot ℓ) ≤ 1/w :=
    (div_le_div_iff₀ hd hw).2 (by simpa using hmul)
  let z : ℝ := Real.arcsin (1/R)
  have hx0 : 0 < 1/R := one_div_pos.2 hR0
  have hx1 : 1/R < 1 := (div_lt_one hR0).2 hR
  have hz0 : 0 ≤ z := by
    have h := Real.arcsin_le_arcsin hx0.le
    simpa [z] using h
  have hz1 : z < Real.pi/2 := Real.arcsin_lt_pi_div_two.2 hx1
  have hcos : Real.cos z=w/R := by
    rw [show Real.cos z=Real.sqrt (1-(1/R)^2) by exact Real.cos_arcsin _]
    have hn := arcsin_root_normalize (j := 0) (c := 1) (T := R) (by norm_num) (by simpa using hR)
    simpa [profileRoot,w] using hn
  have hsin : Real.sin z=1/R := Real.sin_arcsin (by linarith) hx1.le
  have htan : Real.tan z=1/w := by
    rw [Real.tan_eq_sin_div_cos,hsin,hcos]
    field_simp [hR0.ne',hw.ne']
  have harc := Real.arctan_mono hratio
  rw [← htan,Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi/2) < z) hz1] at harc
  exact div_le_div_of_nonneg_right harc Real.pi_pos.le

theorem lengthJ_radicand_pos {T ℓ : ℝ} (hT : 3 < T)
    (hℓ : ℓ ∈ Set.Icc (0 : ℝ) 2) : 0 < (2*(T-2))^2-ℓ^2 := by
  have hX : 2 < 2*(T-2) := by linarith
  have hsum : 0 < 2*(T-2)+ℓ := by linarith [hℓ.1]
  have hdiff : 0 < 2*(T-2)-ℓ := by linarith [hℓ.2]
  nlinarith [mul_pos hsum hdiff]

theorem hasDerivAt_lengthJ {T ℓ : ℝ} (hT : 3 < T)
    (hℓ : ℓ ∈ Set.Ioo (0 : ℝ) 2) :
    HasDerivAt (lengthCapacity .J T) (lengthJFirst T ℓ) ℓ := by
  have hX : 0 < T-2 := by linarith
  have hℓ0 := hℓ.1
  have hx0 : 0 < (ℓ/2)/(T-2) := by positivity
  have hx1 : (ℓ/2)/(T-2) < 1 := (div_lt_one hX).2 (by linarith [hℓ.2])
  have h := ((Real.hasDerivAt_arcsin (by linarith : (ℓ/2)/(T-2) ≠ -1)
    (by linarith : (ℓ/2)/(T-2) ≠ 1)).comp ℓ
      (((hasDerivAt_id ℓ).div_const 2).div_const (T-2))).div_const Real.pi
  have hroot : Real.sqrt (1-((ℓ/2)/(T-2))^2)=lengthJRoot T ℓ/(2*(T-2)) := by
    have hn := arcsin_root_normalize (j := 0) (c := ℓ) (T := 2*(T-2)) hℓ.1
      (by linarith [hℓ.2])
    simpa only [sub_zero,profileRoot,lengthJRoot,div_div] using hn
  have hq : 0 < lengthJRoot T ℓ := Real.sqrt_pos.2
    (lengthJ_radicand_pos hT ⟨hℓ.1.le,hℓ.2.le⟩)
  convert h using 1 <;> try rfl
  rw [hroot]
  unfold lengthJFirst
  field_simp [hX.ne',hq.ne',Real.pi_ne_zero]

theorem hasDerivAt_lengthJFirst {T ℓ : ℝ} (hT : 3 < T)
    (hℓ : ℓ ∈ Set.Icc (0 : ℝ) 2) :
    HasDerivAt (lengthJFirst T) (lengthJSecond T ℓ) ℓ := by
  have hrad := lengthJ_radicand_pos hT hℓ
  have hq : 0 < lengthJRoot T ℓ := Real.sqrt_pos.2 hrad
  have hd : HasDerivAt (lengthJRoot T) (-ℓ/lengthJRoot T ℓ) ℓ := by
    have h := ((hasDerivAt_const ℓ ((2*(T-2))^2)).sub ((hasDerivAt_id ℓ).pow 2)).sqrt hrad.ne'
    convert h using 1 <;> first | rfl | (dsimp [lengthJRoot]; ring)
  have h := (hasDerivAt_const ℓ (1 : ℝ)).div (hd.const_mul Real.pi) (by positivity)
  convert h using 1 <;> try rfl
  unfold lengthJSecond
  field_simp [Real.pi_ne_zero,hq.ne']
  ring

theorem lengthJ_convexOn {T : ℝ} (hT : 3 < T) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (lengthCapacity .J T) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (by fun_prop [lengthCapacity])
    (fun ℓ hℓ => (hasDerivAt_lengthJ hT (by
      simpa only [interior_Icc] using hℓ)).hasDerivWithinAt)
    (fun ℓ hℓ => (hasDerivAt_lengthJFirst hT (by
      have hi : ℓ ∈ Set.Ioo (0 : ℝ) 2 := by simpa only [interior_Icc] using hℓ
      exact ⟨hi.1.le,hi.2.le⟩)).hasDerivWithinAt)
  intro ℓ hℓ
  have hi : ℓ ∈ Set.Ioo (0 : ℝ) 2 := by simpa only [interior_Icc] using hℓ
  have hℓ0 := hi.1
  have hq : 0 < lengthJRoot T ℓ := Real.sqrt_pos.2
    (lengthJ_radicand_pos hT ⟨hi.1.le,hi.2.le⟩)
  unfold lengthJSecond
  positivity

theorem lengthJ_le_chord {T ℓ : ℝ} (hT : 3 < T) (hℓ : ℓ ∈ Set.Icc (0 : ℝ) 2) :
    lengthCapacity .J T ℓ ≤ (ℓ/2)*profile 2 1 T := by
  have hj := (lengthJ_convexOn hT).2
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 2 by norm_num)
    (show (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 by norm_num)
    (show 0 ≤ 1-ℓ/2 by linarith [hℓ.2])
    (show 0 ≤ ℓ/2 by linarith [hℓ.1]) (show (1-ℓ/2)+(ℓ/2)=1 by ring)
  have harg : (1-ℓ/2) • (0 : ℝ)+(ℓ/2) • (2 : ℝ)=ℓ := by
    simp only [smul_eq_mul]
    ring
  rw [harg] at hj
  simpa [smul_eq_mul,lengthCapacity,profile] using hj


end
end DiskCovering.Energy.SupportCapacity
