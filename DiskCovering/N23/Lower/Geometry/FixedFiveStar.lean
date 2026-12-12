module

public import DiskCovering.N23.Lower.Geometry.B13PhysicalFan
public import DiskCovering.N23.Lower.Geometry.B13StarLoss

@[expose] public section

/-! A five-face star with one specified physical opposite edge. Convexity
is proved for the displayed fixed-edge profile, and its two endpoints are
evaluated exactly. The other four faces retain their original angles. -/
namespace DiskCovering.N23.Lower.Geometry.FixedFiveStar
open Root (U U_pos)
open DiskCovering.Geometry.Basic (cross length length_vsub_swap)

open Set DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.N23.Lower.Geometry.TrianglePrice DiskCovering.N23.Lower.Geometry.StarPrice DiskCovering.N23.Lower.Geometry.B13StarLoss DiskCovering.N23.Lower.Geometry.SeamTransport
open scoped BigOperators
noncomputable section

def fixedArea (b t : ℝ) : ℝ := (Real.sin b)^2*(1+Real.cos t)/Real.sin t
def profile (b t : ℝ) : ℝ := fixedArea b t+t/2
def first (b t : ℝ) : ℝ := 1/2-(Real.sin b)^2/(1-Real.cos t)
def second (b t : ℝ) : ℝ := (Real.sin b)^2*Real.sin t/(1-Real.cos t)^2
def H2 (b : ℝ) : ℝ := Real.sin b*(1-Real.cos b)+(Real.pi-b)/2
def starConstant : ℝ := 4*DiskCovering.N23.Lower.Geometry.B13StarLoss.halfPlus-Real.pi

private theorem denominator_pos {t : ℝ} (ht : t∈Ioo (0 : ℝ) Real.pi) : 0<1-Real.cos t := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hc := Real.sin_sq_add_cos_sq t
  nlinarith [Real.cos_le_one t,sq_pos_of_pos hs]

theorem hasDerivAt_profile (b : ℝ) {t : ℝ} (ht : t∈Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (profile b) (first b t) t := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hd := denominator_pos ht
  have hquot := ((Real.hasDerivAt_cos t).const_add 1).div (Real.hasDerivAt_sin t) hs.ne'
  have he : (-Real.sin t*Real.sin t-(1+Real.cos t)*Real.cos t)/(Real.sin t)^2=
      -1/(1-Real.cos t) := by
    have htrig := Real.sin_sq_add_cos_sq t
    have hscaled := congrArg (fun z : ℝ=>(1-Real.cos t)*z) htrig
    field_simp [hs.ne',hd.ne']
    nlinarith
  rw [he] at hquot
  have hh := (hquot.const_mul ((Real.sin b)^2)).add ((hasDerivAt_id t).div_const 2)
  refine (hh.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by
      unfold profile fixedArea
      simp only [Pi.add_apply, Pi.div_apply, id_eq]
      ring)).congr_deriv ?_
  unfold first
  ring

theorem hasDerivAt_first (b : ℝ) {t : ℝ} (ht : t∈Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (first b) (second b t) t := by
  have hd := denominator_pos ht
  have hg : HasDerivAt (fun x : ℝ=>1-Real.cos x) (Real.sin t) t :=
    ((Real.hasDerivAt_cos t).const_sub 1).congr_deriv (by ring)
  have hquot := (hasDerivAt_const t ((Real.sin b)^2)).div hg hd.ne'
  convert (hasDerivAt_const t (1/2 : ℝ)).sub hquot using 1 <;> try rfl
  unfold second
  ring

theorem profile_convex (b : ℝ) : ConvexOn ℝ (Ioo (0 : ℝ) Real.pi) (profile b) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=first b) (f'':=second b) (convex_Ioo _ _)
  · intro t ht
    exact (hasDerivAt_profile b ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hasDerivAt_profile b (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    exact (hasDerivAt_first b (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have ht' := interior_subset ht
    unfold second
    exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.sin_pos_of_pos_of_lt_pi ht'.1 ht'.2).le)
      (sq_nonneg _)

theorem profile_left {b : ℝ} (hb : b∈Ioc (0 : ℝ) (Real.pi/2)) :
    profile b b=DiskCovering.N23.Lower.Geometry.SeamSupport.H1 b := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2,Real.pi_pos])
  unfold profile fixedArea DiskCovering.N23.Lower.Geometry.SeamSupport.H1 DiskCovering.N23.Lower.Geometry.StarPrice.F
  field_simp [hs.ne']

theorem profile_right {b : ℝ} (hb : b∈Ioc (0 : ℝ) (Real.pi/2)) :
    profile b (Real.pi-b)=H2 b := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2,Real.pi_pos])
  unfold profile fixedArea H2
  rw [Real.sin_pi_sub,Real.cos_pi_sub]
  field_simp [hs.ne']
  ring

theorem profile_endpoints {b t : ℝ} (hb : b∈Ioc (0 : ℝ) (Real.pi/2))
    (ht : t∈Icc b (Real.pi-b)) :
    profile b t≤max (DiskCovering.N23.Lower.Geometry.SeamSupport.H1 b) (H2 b) := by
  by_cases he : b=Real.pi/2
  · have ht' : t=b := by linarith [ht.1,ht.2]
    rw [ht',profile_left hb]
    exact le_max_left _ _
  have hden : 0<Real.pi-2*b := by linarith [lt_of_le_of_ne hb.2 he]
  let a : ℝ := (Real.pi-b-t)/(Real.pi-2*b)
  let c : ℝ := (t-b)/(Real.pi-2*b)
  have ha : 0≤a := div_nonneg (by linarith [ht.2]) hden.le
  have hc : 0≤c := div_nonneg (sub_nonneg.mpr ht.1) hden.le
  have hac : a+c=1 := by
    dsimp [a,c]
    rw [← add_div]
    exact (div_eq_one_iff_eq hden.ne').mpr (by ring)
  have hv : a*b+c*(Real.pi-b)=t := by
    dsimp [a,c]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    exact (div_eq_iff hden.ne').mpr (by ring)
  have h₀ : b∈Ioo (0 : ℝ) Real.pi := ⟨hb.1,by linarith [hb.2,Real.pi_pos]⟩
  have h₁ : Real.pi-b∈Ioo (0 : ℝ) Real.pi := ⟨by linarith [hb.2,Real.pi_pos],by linarith [hb.1]⟩
  have hconv := (profile_convex b).2 h₀ h₁ ha hc hac
  simp only [smul_eq_mul,hv] at hconv
  rw [profile_left hb,profile_right hb] at hconv
  have hm₀ := mul_le_mul_of_nonneg_left (le_max_left (DiskCovering.N23.Lower.Geometry.SeamSupport.H1 b) (H2 b)) ha
  have hm₁ := mul_le_mul_of_nonneg_left (le_max_right (DiskCovering.N23.Lower.Geometry.SeamSupport.H1 b) (H2 b)) hc
  calc profile b t ≤ a * DiskCovering.N23.Lower.Geometry.SeamSupport.H1 b + c * H2 b := hconv
    _ ≤ a * max (DiskCovering.N23.Lower.Geometry.SeamSupport.H1 b) (H2 b) + c * max (DiskCovering.N23.Lower.Geometry.SeamSupport.H1 b) (H2 b) := add_le_add hm₀ hm₁
    _ = max (DiskCovering.N23.Lower.Geometry.SeamSupport.H1 b) (H2 b) := by rw [← add_mul, hac, one_mul]

theorem H2_le_H1 {b : ℝ} (hb : b∈Icc (Real.pi/4) (Real.pi/2)) : H2 b≤DiskCovering.N23.Lower.Geometry.SeamSupport.H1 b := by
  let t := Real.pi-2*b
  have ht0 : 0≤t := by dsimp [t];linarith [hb.2]
  have ht1 : t≤Real.pi/2 := by dsimp [t];linarith [hb.1]
  have ht8 : t≤8/5 := by linarith [Real.pi_lt_d20]
  have ht2 : t^2≤3 := by nlinarith
  have ht3 := mul_le_mul_of_nonneg_right ht2 ht0
  have hs := Real.sin_ge_sub_cube ht0
  have hsin : t/2≤Real.sin t := by nlinarith
  have he : Real.sin t=Real.sin (2*b) := by dsimp [t];rw [Real.sin_pi_sub]
  rw [he,Real.sin_two_mul] at hsin
  unfold H2 DiskCovering.N23.Lower.Geometry.SeamSupport.H1 DiskCovering.N23.Lower.Geometry.StarPrice.F
  dsimp [t] at hsin
  nlinarith

theorem H1_small {b : ℝ} (hb : b∈Icc (0 : ℝ) (Real.pi/4)) : DiskCovering.N23.Lower.Geometry.SeamSupport.H1 b≤8/5 := by
  have hquarter : Real.pi/4∈Icc (0 : ℝ) (Real.pi/2) := by constructor <;> linarith [Real.pi_pos]
  have hh := DiskCovering.N23.Lower.Geometry.SeamSupport.H1_tangent hquarter
    (show b∈Icc (0 : ℝ) (Real.pi/2) from ⟨hb.1,by linarith [hb.2,Real.pi_pos]⟩)
  have hfirst : 0≤DiskCovering.N23.Lower.Geometry.SeamSupport.H1First (Real.pi/4) := by
    unfold DiskCovering.N23.Lower.Geometry.SeamSupport.H1First
    rw [show 2*(Real.pi/4)=Real.pi/2 by ring,Real.cos_pi_div_four,Real.cos_pi_div_two]
    positivity
  have hpay := mul_nonpos_of_nonneg_of_nonpos hfirst (sub_nonpos.mpr hb.2)
  have hsqrt : Real.sqrt (2 : ℝ)≤1414213563/10^9 := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ),Real.sq_sqrt (show (0 : ℝ)≤2 by norm_num)]
  have hv : DiskCovering.N23.Lower.Geometry.SeamSupport.H1 (Real.pi/4)≤8/5 := by
    unfold DiskCovering.N23.Lower.Geometry.SeamSupport.H1 DiskCovering.N23.Lower.Geometry.StarPrice.F
    rw [Real.sin_pi_div_four,Real.cos_pi_div_four]
    nlinarith [Real.sq_sqrt (show (0 : ℝ)≤2 by norm_num),Real.pi_lt_d20]
  linarith

theorem H2_small {b : ℝ} (hb : b∈Icc (0 : ℝ) (Real.pi/4)) : H2 b≤8/5 := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hb.1 (by linarith [Real.pi_pos]) hb.2
  rw [Real.cos_pi_div_four] at hc
  have hroot : (1 : ℝ)≤Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ),Real.sq_sqrt (show (0 : ℝ)≤2 by norm_num)]
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hb.1 (by linarith [hb.2,Real.pi_pos])
  have hp := mul_le_mul_of_nonneg_left (show 1-Real.cos b≤1/2 by linarith) hs0
  have hs : Real.sin b ≤ b :=
    (le_abs_self _).trans ((Real.abs_sin_le_abs : |Real.sin b| ≤ |b|).trans_eq (abs_of_nonneg hb.1))
  unfold H2
  nlinarith [Real.pi_lt_d20]

private theorem chord_pos_of_nondegenerate {a b c : Point}
    (hne : cross (DiskCovering.Geometry.Basic.vsub b a) (DiskCovering.Geometry.Basic.vsub c a)≠0) : 0<length (DiskCovering.Geometry.Basic.vsub c b) := by
  have hcross : cross (DiskCovering.Geometry.Basic.vsub a b) (DiskCovering.Geometry.Basic.vsub c b)= -cross (DiskCovering.Geometry.Basic.vsub b a) (DiskCovering.Geometry.Basic.vsub c a) := by
    unfold cross DiskCovering.Geometry.Basic.vsub
    ring
  have hn : cross (DiskCovering.Geometry.Basic.vsub a b) (DiskCovering.Geometry.Basic.vsub c b)≠0 := by rw [hcross];exact neg_ne_zero.mpr hne
  by_cases hp : 0<cross (DiskCovering.Geometry.Basic.vsub a b) (DiskCovering.Geometry.Basic.vsub c b)
  · exact (DiskCovering.Geometry.Basic.VectorAngle.lengths_pos_of_cross_pos hp).2
  · have hs : 0<cross (DiskCovering.Geometry.Basic.vsub c b) (DiskCovering.Geometry.Basic.vsub a b) := by
      have he : cross (DiskCovering.Geometry.Basic.vsub c b) (DiskCovering.Geometry.Basic.vsub a b)= -cross (DiskCovering.Geometry.Basic.vsub a b) (DiskCovering.Geometry.Basic.vsub c b) := by unfold cross;ring
      rw [he]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hn)
    exact (DiskCovering.Geometry.Basic.VectorAngle.lengths_pos_of_cross_pos hs).1

theorem actual_profile {a b c o : Point} {R : ℝ}
    (hR : 0≤R) (hRU : R≤U)
    (ha : sqDist a o=R^2) (hb : sqDist b o=R^2) (hc : sqDist c o=R^2)
    (hne : cross (DiskCovering.Geometry.Basic.vsub b a) (DiskCovering.Geometry.Basic.vsub c a)≠0) :
    triangleArea a b c+U^2/2*DiskCovering.Geometry.Basic.VectorAngle.angle (DiskCovering.Geometry.Basic.vsub b a) (DiskCovering.Geometry.Basic.vsub c a)≤
      U^2*max (DiskCovering.N23.Lower.Geometry.SeamSupport.H1 (actualBeta b c)) (H2 (actualBeta b c)) := by
  let t := DiskCovering.Geometry.Basic.VectorAngle.angle (DiskCovering.Geometry.Basic.vsub b a) (DiskCovering.Geometry.Basic.vsub c a)
  let A := DiskCovering.Geometry.Basic.VectorAngle.angle (DiskCovering.Geometry.Basic.vsub c b) (DiskCovering.Geometry.Basic.vsub a b)
  let B := DiskCovering.Geometry.Basic.VectorAngle.angle (DiskCovering.Geometry.Basic.vsub a c) (DiskCovering.Geometry.Basic.vsub b c)
  let u := actualBeta b c
  have ht := DiskCovering.Geometry.Basic.VectorAngle.angle_pos_lt_pi_of_cross_ne hne
  have hsin := DiskCovering.Geometry.Basic.TriangleChordAngles.actual_sine hR ha hb hc hne
  rw [length_vsub_swap b c] at hsin
  have hs0 : 0<Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have harg : length (DiskCovering.Geometry.Basic.vsub c b)/(2*U)∈Ioc (0 : ℝ) 1 := by
    refine ⟨div_pos (chord_pos_of_nondegenerate hne) (mul_pos (by norm_num) U_pos),?_⟩
    apply (div_le_one (mul_pos (by norm_num) U_pos)).mpr
    have hp := mul_le_mul_of_nonneg_left (Real.sin_le_one t) hR
    rw [hsin]
    nlinarith
  have hu : u∈Ioc (0 : ℝ) (Real.pi/2) :=
    ⟨Real.arcsin_pos.mpr harg.1,Real.arcsin_le_pi_div_two _⟩
  have hus : Real.sin u=length (DiskCovering.Geometry.Basic.vsub c b)/(2*U) :=
    Real.sin_arcsin (by linarith [harg.1]) harg.2
  have hrel : U*Real.sin u=R*Real.sin t := by
    rw [hus,hsin]
    field_simp [U_pos.ne']
    ring
  have hut : u≤t := DiskCovering.N23.Lower.Geometry.B13PhysicalFan.halfChord_le_angle hR hRU ha hb hc hne
  have htupper : t≤Real.pi-u := by
    by_cases hh : t≤Real.pi/2
    · linarith [hu.2]
    · have hsle : length (DiskCovering.Geometry.Basic.vsub c b)/(2*U)≤Real.sin (Real.pi-t) := by
        rw [Real.sin_pi_sub,hsin]
        apply (div_le_iff₀ (mul_pos (by norm_num) U_pos)).mpr
        have hp := mul_le_mul_of_nonneg_right hRU hs0.le
        nlinarith
      have hia := Real.arcsin_le_arcsin hsle
      rw [Real.arcsin_sin (by linarith [ht.2,Real.pi_pos])
        (by linarith [le_of_not_ge hh])] at hia
      change u ≤ Real.pi - t at hia
      linarith
  have hdomain : angleDomain t A B :=
    ⟨⟨ht.1.le,ht.2.le⟩,DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc _ _,DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc _ _,
      DiskCovering.Geometry.Basic.TriangleChordAngles.triangle_angle_sum hne⟩
  have hA := mul_le_mul_of_nonneg_left (DiskCovering.N23.Lower.Geometry.StarPrice.normalizedArea_le_F hdomain) (sq_nonneg R)
  have harea := DiskCovering.N23.Lower.Geometry.TrianglePrice.actual_area_eq hR ha hb hc hne
  have hid : R^2*DiskCovering.N23.Lower.Geometry.StarPrice.F t=U^2*fixedArea u t := by
    have hsquare := congrArg (fun z : ℝ=>z^2) hrel
    unfold fixedArea DiskCovering.N23.Lower.Geometry.StarPrice.F
    field_simp [hs0.ne']
    nlinarith [congrArg (fun z : ℝ=>z*(1+Real.cos t)) hsquare]
  have hface : triangleArea a b c≤U^2*fixedArea u t := by
    rw [harea]
    change R^2*normalizedArea t A B≤_
    exact hA.trans_eq hid
  have hbound := mul_le_mul_of_nonneg_left (profile_endpoints hu ⟨hut,htupper⟩) (sq_nonneg U)
  unfold profile at hbound
  nlinarith

/-- The index of the specified face is retained in the actual five-face
star; all other four faces use the universal half-angle price. -/
theorem actual_star (s : Point) (vertex witness : Fin 5→Point)
    (next : Fin 5→Fin 5) (R : Fin 5→ℝ) (special : Fin 5)
    (hR : ∀ i,0≤R i) (hRU : ∀ i,R i≤U)
    (hs : ∀ i,sqDist s (witness i)=(R i)^2)
    (hl : ∀ i,sqDist (vertex i) (witness i)=(R i)^2)
    (hr : ∀ i,sqDist (vertex (next i)) (witness i)=(R i)^2)
    (hne : ∀ i,cross (DiskCovering.Geometry.Basic.vsub (vertex i) s) (DiskCovering.Geometry.Basic.vsub (vertex (next i)) s)≠0)
    (hangles : (∑ i,DiskCovering.Geometry.Basic.VectorAngle.angle (DiskCovering.Geometry.Basic.vsub (vertex i) s) (DiskCovering.Geometry.Basic.vsub (vertex (next i)) s))=2*Real.pi) :
    (∑ i,triangleArea s (vertex i) (vertex (next i)))≤
      U^2*(starConstant+max (DiskCovering.N23.Lower.Geometry.SeamSupport.H1 (actualBeta (vertex special) (vertex (next special))))
        (H2 (actualBeta (vertex special) (vertex (next special))))) := by
  classical
  let area := fun i=>triangleArea s (vertex i) (vertex (next i))
  let ang := fun i=>DiskCovering.Geometry.Basic.VectorAngle.angle (DiskCovering.Geometry.Basic.vsub (vertex i) s) (DiskCovering.Geometry.Basic.vsub (vertex (next i)) s)
  have hspecial := actual_profile (hR special) (hRU special)
    (hs special) (hl special) (hr special) (hne special)
  have hother (i : Fin 5) := DiskCovering.N23.Lower.Geometry.StarPrice.actual_face_price (hR i) U_pos.le (hRU i)
    (hs i) (hl i) (hr i) (hne i) DiskCovering.N23.Lower.Geometry.B13StarLoss.half_positive
  have hsum := Finset.sum_le_sum (s:=Finset.univ.erase special)
    (fun i (_ : i∈Finset.univ.erase special)=>hother i)
  have hcard : (Finset.univ.erase special).card=4 := by simp
  have ha := Finset.sum_erase_add Finset.univ area (Finset.mem_univ special)
  have ht := Finset.sum_erase_add Finset.univ ang (Finset.mem_univ special)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,hcard,nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  change (∑ i,ang i)=2*Real.pi at hangles
  dsimp [area,ang] at ha ht
  unfold starConstant
  nlinarith

end
end DiskCovering.N23.Lower.Geometry.FixedFiveStar
