module

public import DiskCovering.N23.Lower.Geometry.PortSecantCertificate
public import DiskCovering.N23.Lower.Geometry.VariableShadowSound
public import DiskCovering.N23.Lower.Geometry.SharedEarPhase

@[expose] public section

/-! Complete phase and physical-arc soundness of the fixed port table.
Convexity in the true sine value extends the nine node bounds, and a
concave sine tangent bounds every phase in each of the eight segments. -/
namespace DiskCovering.N23.Lower.Geometry.PortSecantCertificate
open Root (U)

open Energy.SupportCapacity Exact.Interval Energy.SupportCapacity.TangentCertificate
noncomputable section

def shadow (d : Certificate) (a t : ℝ) : ℝ :=
  ((d.coefficient : ℝ)*DiskCovering.N23.Lower.Geometry.VariableShadow.value (1+t) a+
    (d.narrow : ℝ)*DiskCovering.N23.Lower.Geometry.VariableShadow.value 1 a)/4+(d.constant : ℝ)+(d.sineTerm : ℝ)*t

theorem nonnegative {d : Certificate} (h : check d = true) :
    (0 : ℝ) ≤ d.coefficient ∧ (0 : ℝ) ≤ d.narrow ∧ (0 : ℝ) ≤ d.sineTerm := by
  exact_mod_cast of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem node_sine {d : Certificate} (h : check d = true) (i : Fin 9) :
    Contains (d.nodes i).sine (Real.sin (Real.pi*(knot i.val : ℝ))) := by
  have hn := node_checked h i
  exact checkSinPi_sound (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hn).2).2).1

theorem node_bound {d : Certificate} (h : check d = true) (i : Fin 9)
    {a : ℝ} (ha : a ∈ physicalDomain U) :
    shadow d a (Real.sin (Real.pi*(knot i.val : ℝ)))+(d.price : ℝ)*a ≤
      ((d.nodes i).bound : ℝ) := by
  have hn := node_checked h i
  rcases Bool.and_eq_true_iff.mp hn with ⟨hw,hn⟩
  rcases Bool.and_eq_true_iff.mp hn with ⟨hN,hn⟩
  rcases Bool.and_eq_true_iff.mp hn with ⟨hs,hf⟩
  rcases of_decide_eq_true hf with ⟨hc,hspan,hprice,hcost⟩
  have hsine := checkSinPi_sound hs
  have hclip : Real.sin (Real.pi*(knot i.val : ℝ)) ≤ (sineUpper (d.nodes i) : ℝ) := by
    simpa only [sineUpper,Rat.cast_min,Rat.cast_one] using
      le_min (Real.sin_le_one _) hsine.2
  have hspan' : 1+Real.sin (Real.pi*(knot i.val : ℝ)) ≤ ((d.nodes i).wide.span : ℝ) := by
    have hc' : (1 : ℝ)+(sineUpper (d.nodes i) : ℝ) ≤ ((d.nodes i).wide.span : ℝ) := by
      exact_mod_cast hc
    linarith only [hclip,hc']
  have hwide := (DiskCovering.N23.Lower.Geometry.VariableShadow.mono_span ha hspan').trans
    (DiskCovering.N23.Lower.Geometry.VariableShadowCertificate.affine_bound hw ha)
  have hnarrow := DiskCovering.N23.Lower.Geometry.VariableShadowCertificate.affine_bound hN ha
  rw [hspan] at hnarrow
  have hnn := nonnegative h
  have hw' := mul_le_mul_of_nonneg_left hwide hnn.1
  have hn' := mul_le_mul_of_nonneg_left hnarrow hnn.2.1
  have ht' := mul_le_mul_of_nonneg_left hclip hnn.2.2
  have hpr : (d.coefficient : ℝ)*((d.nodes i).wide.price : ℝ)+
      (d.narrow : ℝ)*((d.nodes i).narrow.price : ℝ) = 4*(d.price : ℝ) := by
    exact_mod_cast hprice
  have hcost' : ((d.coefficient : ℝ)*((d.nodes i).wide.intercept : ℝ)+
      (d.narrow : ℝ)*((d.nodes i).narrow.intercept : ℝ))/4+(d.constant : ℝ)+
      (d.sineTerm : ℝ)*(sineUpper (d.nodes i) : ℝ) ≤ ((d.nodes i).bound : ℝ) := by
    exact_mod_cast hcost
  have hpriceA := congrArg (fun x : ℝ => x*a) hpr
  norm_num only [Rat.cast_one] at hn'
  unfold shadow
  nlinarith only [hw',hn',ht',hcost',hpriceA]

theorem shadow_secant {d : Certificate} (h : check d = true)
    {a t₀ t₁ t u : ℝ} (ha : a ∈ physicalDomain U)
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (ht : t = (1-u)*t₀+u*t₁) :
    shadow d a t ≤ (1-u)*shadow d a t₀+u*shadow d a t₁ := by
  let L := radialT U a-1
  have hL : 2 < L := by
    dsimp only [L]
    linarith only [(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1]
  have hx : (1+t₀)/L ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith only [ht₀.1]) (by linarith only [hL]),
      (div_le_one (by linarith only [hL])).mpr (by linarith only [ht₀.2,hL])⟩
  have hy : (1+t₁)/L ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith only [ht₁.1]) (by linarith only [hL]),
      (div_le_one (by linarith only [hL])).mpr (by linarith only [ht₁.2,hL])⟩
  have hm := DiskCovering.N23.Lower.Geometry.SharedEarPhase.arcsin_mix hx hy hu
  have he : (1-u)*((1+t₀)/L)+u*((1+t₁)/L) = (1+t)/L := by rw [ht]; ring
  rw [he] at hm
  have hv := div_le_div_of_nonneg_right hm Real.pi_pos.le
  have hval : DiskCovering.N23.Lower.Geometry.VariableShadow.value (1+t) a ≤
      (1-u)*DiskCovering.N23.Lower.Geometry.VariableShadow.value (1+t₀) a+u*DiskCovering.N23.Lower.Geometry.VariableShadow.value (1+t₁) a := by
    simpa only [DiskCovering.N23.Lower.Geometry.VariableShadow.value,profile,L,add_div,mul_div_assoc] using hv
  have hc := mul_le_mul_of_nonneg_left hval (nonnegative h).1
  unfold shadow
  rw [ht] at hc ⊢
  nlinarith only [hc]

theorem segment_phase_bound {d : Certificate} (h : check d = true) (i : Fin 8)
    {p : ℝ} (hp : (knot i.val : ℝ) ≤ p ∧ p ≤ (knot (i.val+1) : ℝ)) :
    ((d.segments i).intercept : ℝ)+((d.segments i).slope : ℝ)*Real.sin (Real.pi*p)-
      (d.eta : ℝ)*p/2 ≤ (d.bound : ℝ) := by
  have hs := segment_checked h i
  rcases Bool.and_eq_true_iff.mp hs with ⟨hf,hs⟩
  rcases of_decide_eq_true hf with ⟨hsl,ha₀,ha₁,ht,hleft,hright,hgate⟩
  rcases Bool.and_eq_true_iff.mp hs with ⟨hsi,hco⟩
  have hsin := checkSinPi_sound hsi
  have hcos := checkCosPi_sound hco
  have h0 : (0 : ℝ) ≤ (knot i.val : ℝ) := by unfold knot; positivity
  have h1 : (knot (i.val+1) : ℝ) ≤ 1/2 := by
    have hn : i.val+1 ≤ 8 := by omega
    unfold knot
    push_cast
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr (by
      have h := (Nat.cast_le (α := ℝ)).mpr hn
      norm_num at h ⊢
      exact h)
  have hanchor : ((d.segments i).anchor : ℝ) ∈ Set.Icc (0 : ℝ) (1/2) := by
    have hlo : (knot i.val : ℝ) ≤ ((d.segments i).anchor : ℝ) := by exact_mod_cast ha₀
    have hhi : ((d.segments i).anchor : ℝ) ≤ (knot (i.val+1) : ℝ) := by exact_mod_cast ha₁
    exact ⟨h0.trans hlo,hhi.trans h1⟩
  have htangent := Energy.Analytic.ConcaveSupportCertificate.le_tangent DiskCovering.N23.Lower.Geometry.SharedEarPhase.sine_concave
    (show Real.pi*((d.segments i).anchor : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi/2) by
      constructor <;> nlinarith only [hanchor.1,hanchor.2,Real.pi_pos])
    (show Real.pi*p ∈ Set.Icc (0 : ℝ) (Real.pi/2) by
      constructor <;> nlinarith only [hp.1,hp.2,h0,h1,Real.pi_pos])
    (Real.hasDerivAt_sin _)
  have hsl' : (0 : ℝ) ≤ (d.segments i).slope := by exact_mod_cast hsl
  have hm := mul_le_mul_of_nonneg_left htangent hsl'
  have hd := subBounds_contains
    (scaleBounds_contains (mulBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains hcos) (d.segments i).slope)
    (pointBounds_contains (d.eta/2))
  have hv := subBounds_contains
    (addBounds_contains (pointBounds_contains (d.segments i).intercept)
      (scaleBounds_contains hsin (d.segments i).slope))
    (pointBounds_contains (d.eta*(d.segments i).anchor/2))
  have hvUpper := hv.2
  have hr : Contains ⟨knot i.val-(d.segments i).anchor,
      knot (i.val+1)-(d.segments i).anchor⟩ (p-((d.segments i).anchor : ℝ)) := by
    constructor <;> push_cast <;> linarith only [hp.1,hp.2]
  have he := (mulBounds_contains hd hr).2
  have hb : ((phaseValue d (d.segments i)).hi : ℝ)+((phaseError d i).hi : ℝ) ≤
      (d.bound : ℝ) := by exact_mod_cast hgate
  change ((d.segments i).intercept : ℝ)+
    Real.sin (Real.pi*((d.segments i).anchor : ℝ))*((d.segments i).slope : ℝ)-
      ((d.eta*(d.segments i).anchor/2 : ℚ) : ℝ) ≤ ((phaseValue d (d.segments i)).hi : ℝ) at hvUpper
  change ((Real.pi*Real.cos (Real.pi*((d.segments i).anchor : ℝ)))*((d.segments i).slope : ℝ)-
    ((d.eta/2 : ℚ) : ℝ))*(p-((d.segments i).anchor : ℝ)) ≤ ((phaseError d i).hi : ℝ) at he
  push_cast at hvUpper he
  nlinarith only [hm,hvUpper,he,hb]

private theorem phase_cover {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1/2)) :
    ∃ i : Fin 8,(knot i.val : ℝ) ≤ p ∧ p ≤ (knot (i.val+1) : ℝ) := by
  by_cases h0 : p ≤ 1/16
  · exact ⟨0,by norm_num [knot]; exact ⟨hp.1,h0⟩⟩
  by_cases h1 : p ≤ 2/16
  · refine ⟨1,?_⟩; norm_num [knot] ; constructor <;> linarith only [h0,h1]
  by_cases h2 : p ≤ 3/16
  · refine ⟨2,?_⟩; norm_num [knot] ; constructor <;> linarith only [h1,h2]
  by_cases h3 : p ≤ 4/16
  · refine ⟨3,?_⟩; norm_num [knot] ; constructor <;> linarith only [h2,h3]
  by_cases h4 : p ≤ 5/16
  · refine ⟨4,?_⟩; norm_num [knot] ; constructor <;> linarith only [h3,h4]
  by_cases h5 : p ≤ 6/16
  · refine ⟨5,?_⟩; norm_num [knot] ; constructor <;> linarith only [h4,h5]
  by_cases h6 : p ≤ 7/16
  · refine ⟨6,?_⟩; norm_num [knot] ; constructor <;> linarith only [h5,h6]
  refine ⟨7,?_⟩
  norm_num [knot]
  exact ⟨(lt_of_not_ge h6).le,hp.2⟩

theorem bound {d : Certificate} (h : check d = true) {a p : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2)) :
    shadow d a (Real.sin (Real.pi*p))-(d.eta : ℝ)*p/2+(d.price : ℝ)*a ≤ (d.bound : ℝ) := by
  obtain ⟨i,hip⟩ := phase_cover hp
  have hs := segment_checked h i
  rcases of_decide_eq_true (Bool.and_eq_true_iff.mp hs).1 with
    ⟨hsl,ha₀,ha₁,ht,hleft,hright,hgate⟩
  let t₀ := Real.sin (Real.pi*(knot i.val : ℝ))
  let t₁ := Real.sin (Real.pi*(knot (i.val+1) : ℝ))
  let t := Real.sin (Real.pi*p)
  have hn₀ := node_sine h i.castSucc
  have hn₁ := node_sine h i.succ
  change Contains (d.nodes i.castSucc).sine t₀ at hn₀
  change Contains (d.nodes i.succ).sine t₁ at hn₁
  have htg : ((d.nodes i.castSucc).sine.hi : ℝ) < ((d.nodes i.succ).sine.lo : ℝ) := by
    exact_mod_cast ht
  have hgap : t₀ < t₁ := hn₀.2.trans_lt (htg.trans_le hn₁.1)
  have hphase₀ : (0 : ℝ) ≤ (knot i.val : ℝ) := by unfold knot; positivity
  have hphase₁ : (knot (i.val+1) : ℝ) ≤ 1/2 := by
    unfold knot
    push_cast
    have hn : (i.val+1 : ℕ) ≤ 8 := by omega
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr (by
      have h := (Nat.cast_le (α := ℝ)).mpr hn
      norm_num at h ⊢
      exact h)
  have h₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hphase₀)
      (by nlinarith only [hphase₀,hip.1,hp.2,Real.pi_pos]),Real.sin_le_one _⟩
  have h₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [t₁,knot]; positivity)
      (by nlinarith only [hphase₁,Real.pi_pos]),Real.sin_le_one _⟩
  have hbetween : t₀ ≤ t ∧ t ≤ t₁ := by
    constructor
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith only [hphase₀,Real.pi_pos])
        (by nlinarith only [hp.2,Real.pi_pos])
        (mul_le_mul_of_nonneg_left hip.1 Real.pi_pos.le)
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith only [hp.1,Real.pi_pos])
        (by nlinarith only [hphase₁,Real.pi_pos])
        (mul_le_mul_of_nonneg_left hip.2 Real.pi_pos.le)
  let u := (t-t₀)/(t₁-t₀)
  have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hbetween.1) (sub_pos.mpr hgap).le,
      (div_le_one (sub_pos.mpr hgap)).mpr (by linarith only [hbetween.2])⟩
  have he : t = (1-u)*t₀+u*t₁ := by
    dsimp only [u]
    field_simp [(sub_pos.mpr hgap).ne']
    ring
  have hc := shadow_secant h ha h₀ h₁ hu he
  have hnleft := node_bound h i.castSucc ha
  have hnright := node_bound h i.succ ha
  have hsl' : (0 : ℝ) ≤ (d.segments i).slope := by exact_mod_cast hsl
  have hL : ((d.nodes i.castSucc).bound : ℝ) ≤ ((d.segments i).intercept : ℝ)+
      ((d.segments i).slope : ℝ)*t₀ := by
    have hcast : ((d.nodes i.castSucc).bound : ℝ) ≤ ((d.segments i).intercept : ℝ)+
        ((d.segments i).slope : ℝ)*((d.nodes i.castSucc).sine.lo : ℝ) := by exact_mod_cast hleft
    exact hcast.trans (add_le_add_right (mul_le_mul_of_nonneg_left hn₀.1 hsl') _)
  have hR : ((d.nodes i.succ).bound : ℝ) ≤ ((d.segments i).intercept : ℝ)+
      ((d.segments i).slope : ℝ)*t₁ := by
    have hcast : ((d.nodes i.succ).bound : ℝ) ≤ ((d.segments i).intercept : ℝ)+
        ((d.segments i).slope : ℝ)*((d.nodes i.succ).sine.lo : ℝ) := by exact_mod_cast hright
    exact hcast.trans (add_le_add_right (mul_le_mul_of_nonneg_left hn₁.1 hsl') _)
  have hnleft' : shadow d a t₀ + (d.price : ℝ)*a ≤ _ := hnleft.trans hL
  have hnright' : shadow d a t₁ + (d.price : ℝ)*a ≤ _ := hnright.trans hR
  have hl := mul_le_mul_of_nonneg_left hnleft' (sub_nonneg.mpr hu.2)
  have hr := mul_le_mul_of_nonneg_left hnright' hu.1
  have hb := segment_phase_bound h i hip
  have hweight := congrArg (fun x : ℝ => ((d.segments i).slope : ℝ)*x) he
  change shadow d a t-(d.eta : ℝ)*p/2+(d.price : ℝ)*a ≤ _
  change ((d.segments i).intercept : ℝ)+((d.segments i).slope : ℝ)*t-
    (d.eta : ℝ)*p/2 ≤ _ at hb
  nlinarith only [hc,hl,hr,hb,hweight]

end
end DiskCovering.N23.Lower.Geometry.PortSecantCertificate
