module

public import DiskCovering.N24.Lower.B16.OriginalFacePrice
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace DiskCovering.N24.Lower.B16.ChordSupport
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N24.Lower.B16.OriginalFacePrice
noncomputable section

/-- Slope of the acute charge with respect to the squared chord, at a
reference half-chord `sin u`. This expression makes monotonicity in
the reference angle valid for the entire signed price interval. -/
def slope (h u : ℝ) : ℝ :=
  1 / (8 * Real.sin u) + (1+h)/8 * (Real.cos u / Real.sin u) -
    (1-h)/8 * (Real.sin u / Real.cos u)

private theorem sc_pos {u : ℝ} (hu : u∈Set.Ioo 0 (Real.pi/2)) :
    0<Real.sin u ∧ 0<Real.cos u :=
  ⟨Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith only [hu.2,Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hu.1,Real.pi_pos],hu.2⟩⟩

theorem slope_antitone {h : ℝ} (hp : h∈Set.Icc (-1:ℝ) 1) :
    AntitoneOn (slope h) (Set.Ioo (0:ℝ) (Real.pi/2)) := by
  intro x hx y hy hxy
  obtain ⟨sx,cx⟩:=sc_pos hx
  obtain ⟨sy,cy⟩:=sc_pos hy
  have s := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2)≤x by linarith only [hx.1,Real.pi_pos]) hy.2.le hxy
  have c := Real.cos_le_cos_of_nonneg_of_le_pi hx.1.le
    (show y≤Real.pi by linarith only [hy.2,Real.pi_pos]) hxy
  have cot : Real.cos y/Real.sin y ≤ Real.cos x/Real.sin x :=
    (div_le_div_of_nonneg_right c sy.le).trans (div_le_div_of_nonneg_left cx.le sx s)
  have tan : Real.sin x/Real.cos x ≤ Real.sin y/Real.cos y :=
    (div_le_div_of_nonneg_right s cx.le).trans (div_le_div_of_nonneg_left sy.le cy c)
  have inv : 1/(8*Real.sin y) ≤ 1/(8*Real.sin x) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left s (by norm_num))
  exact sub_le_sub (add_le_add inv (mul_le_mul_of_nonneg_left cot (by linarith only [hp.1])))
    (mul_le_mul_of_nonneg_left tan (by linarith only [hp.2]))

private theorem slope_identity (h : ℝ) {u : ℝ} (hu : u∈Set.Ioo 0 (Real.pi/2)) :
    8*(Real.sin u * Real.cos u)*slope h u =
      Real.cos u + (Real.cos u)^2 - (Real.sin u)^2 + h := by
  obtain ⟨s,c⟩:=sc_pos hu
  calc
    _ = Real.cos u+(1+h)*(Real.cos u)^2-(1-h)*(Real.sin u)^2 := by
      unfold slope
      field_simp [s.ne',c.ne']
    _ = _ := by linear_combination h * (Real.sin_sq_add_cos_sq u)

private def residual (h b u : ℝ) : ℝ :=
  Real.sin u*(1+Real.cos u)+h*u-b*(4*(Real.sin u)^2)

private theorem residual_deriv (h b : ℝ) {u : ℝ} (hu : u∈Set.Ioo 0 (Real.pi/2)) :
    HasDerivAt (residual h b) (8*(Real.sin u*Real.cos u)*(slope h u-b)) u := by
  have hs := Real.hasDerivAt_sin u
  have hc := Real.hasDerivAt_cos u
  have d := ((hs.mul (hc.const_add 1)).add ((hasDerivAt_id u).const_mul h)).sub
    (((hs.pow 2).const_mul 4).const_mul b)
  rw [mul_sub,slope_identity h hu]
  convert d using 1 <;> first | rfl | ring

/-- A tangent at an interior reference bounds the actual acute charge on the
whole closed chord interval, including a diameter and the zero-chord limit. -/
theorem acute_tangent {h u : ℝ} (hp : h∈Set.Icc (-1:ℝ) 1)
    (hu : u∈Set.Ioo 0 (Real.pi/2)) {v : ℝ} (hv : v∈Set.Icc (0:ℝ) 1) :
    acute v h ≤ Real.sin u*(1+Real.cos u)+h*u+
      slope h u*(4*v^2-4*(Real.sin u)^2) := by
  let b:=slope h u
  let a:=Real.arcsin v
  have a0 : 0≤a := Real.arcsin_nonneg.mpr hv.1
  have a1 : a≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have sa : Real.sin a=v := Real.sin_arcsin (by linarith only [hv.1]) hv.2
  have ca : Real.cos a=Real.sqrt (1-v^2) := Real.cos_arcsin v
  have cont : Continuous (residual h b) := by unfold residual; fun_prop
  have top : residual h b a≤residual h b u := by
    rcases le_total a u with au|ua
    · apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u) cont.continuousOn
        (f':=fun x=>8*(Real.sin x*Real.cos x)*(slope h x-b)) _ _
        (Set.mem_Icc.mpr ⟨a0,au⟩) (Set.mem_Icc.mpr ⟨hu.1.le,le_rfl⟩) au
      · intro x hx
        rw [interior_Icc] at hx
        exact (residual_deriv h b ⟨hx.1,hx.2.trans hu.2⟩).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have inside : x∈Set.Ioo (0:ℝ) (Real.pi/2) := ⟨hx.1,hx.2.trans hu.2⟩
        have front := sc_pos inside
        exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg front.1.le front.2.le))
          (sub_nonneg.mpr (slope_antitone hp inside hu hx.2.le))
    · apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u (Real.pi/2)) cont.continuousOn
        (f':=fun x=>8*(Real.sin x*Real.cos x)*(slope h x-b)) _ _
        (Set.mem_Icc.mpr ⟨le_rfl,hu.2.le⟩) (Set.mem_Icc.mpr ⟨ua,a1⟩) ua
      · intro x hx
        rw [interior_Icc] at hx
        exact (residual_deriv h b ⟨hu.1.trans hx.1,hx.2⟩).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have inside : x∈Set.Ioo (0:ℝ) (Real.pi/2) := ⟨hu.1.trans hx.1,hx.2⟩
        have front:=sc_pos inside
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (mul_nonneg front.1.le front.2.le))
          (sub_nonpos.mpr (slope_antitone hp hu inside hx.1.le))
  dsimp only [residual] at top
  rw [sa,ca] at top
  unfold acute
  dsimp only [b,a] at top
  linarith only [top]

/-- The supplementary price lies below its endpoint maximum for all real
weights. Jordan's cosine bound pays the entire arc between the endpoints. -/
theorem obtuse_endpoints (h : ℝ) {v : ℝ} (hv : v∈Set.Icc (0:ℝ) 1) :
    obtuse v h ≤ max (h*Real.pi) (1+h*Real.pi/2) := by
  let a:=Real.arcsin v
  have ha : 0≤a := Real.arcsin_nonneg.mpr hv.1
  have hb : a≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have j:=Real.one_sub_mul_le_cos ha hb
  have c : 0≤1-Real.cos a := sub_nonneg.mpr (Real.cos_le_one _)
  have base : v*(1-Real.cos a) ≤ 2/Real.pi*a :=
    (mul_le_of_le_one_left c hv.2).trans (by linarith only [j])
  have eq : obtuse v h=v*(1-Real.cos a)+h*(Real.pi-a) := by
    change obtuse v h=v*(1-Real.cos (Real.arcsin v))+h*(Real.pi-Real.arcsin v)
    simp only [obtuse,Real.cos_arcsin]
  rw [eq]
  by_cases pos : 0≤2/Real.pi-h
  · apply le_trans _ (le_max_right _ _)
    have E:=mul_le_mul_of_nonneg_left hb pos
    have norm : 2/Real.pi*(Real.pi/2)=1 := by field_simp [Real.pi_ne_zero]
    linarith only [base,E,norm]
  · apply le_trans _ (le_max_left _ _)
    have E:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge pos) ha
    linarith only [base,E]

/-- A nonpositive shell price absorbs the supplementary branch pointwise. -/
theorem obtuse_le_acute {h v : ℝ} (hp : h≤0) (hv : v∈Set.Icc (0:ℝ) 1) :
    obtuse v h≤acute v h := by
  have x := Real.arcsin_le_pi_div_two v
  have H:=mul_le_mul_of_nonpos_left (show Real.arcsin v≤Real.pi-Real.arcsin v by linarith only [x]) hp
  have S:=mul_nonneg hv.1 (Real.sqrt_nonneg (1-v^2))
  unfold obtuse acute
  linarith only [S,H]

/-- Derivative of the supplementary charge in the squared-chord coordinate.
The first term uses the half-angle identity, so that monotonicity, including
the endpoint prices zero and one, needs no singular second derivative. -/
private def otherSlope (h u : ℝ) :=
  (1/8:ℝ)*(Real.sin u/(1+Real.cos u))-h/8*(Real.cos u/Real.sin u)+
    (1-h)/8*(Real.sin u/Real.cos u)

private theorem other_monotone {h : ℝ} (hp : h∈Set.Icc (0:ℝ) 1) :
    MonotoneOn (otherSlope h) (Set.Ioo (0:ℝ) (Real.pi/2)) := by
  intro x hx y hy xy
  obtain ⟨sx,cx⟩:=sc_pos hx
  obtain ⟨sy,cy⟩:=sc_pos hy
  have s := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2)≤x by linarith only [hx.1,Real.pi_pos]) hy.2.le xy
  have c := Real.cos_le_cos_of_nonneg_of_le_pi hx.1.le
    (show y≤Real.pi by linarith only [hy.2,Real.pi_pos]) xy
  have cot : Real.cos y/Real.sin y ≤ Real.cos x/Real.sin x :=
    (div_le_div_of_nonneg_right c sy.le).trans (div_le_div_of_nonneg_left cx.le sx s)
  have tan : Real.sin x/Real.cos x ≤ Real.sin y/Real.cos y :=
    (div_le_div_of_nonneg_right s cx.le).trans (div_le_div_of_nonneg_left sy.le cy c)
  have half : Real.sin x/(1+Real.cos x)≤Real.sin y/(1+Real.cos y) :=
    (div_le_div_of_nonneg_right s (by positivity)).trans
      (div_le_div_of_nonneg_left sy.le (by positivity) (add_le_add (le_refl (1 : ℝ)) c))
  exact add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left half (by norm_num))
      (mul_le_mul_of_nonneg_left cot (by linarith only [hp.1])))
    (mul_le_mul_of_nonneg_left tan (by linarith only [hp.2]))

private def otherResidual (h b u : ℝ) :=
  Real.sin u*(1-Real.cos u)+h*(Real.pi-u)-b*(4*(Real.sin u)^2)

private theorem other_deriv (h b : ℝ) {u : ℝ} (hu : u∈Set.Ioo 0 (Real.pi/2)) :
    HasDerivAt (otherResidual h b) (8*(Real.sin u*Real.cos u)*(otherSlope h u-b)) u := by
  have hs:=Real.hasDerivAt_sin u
  have hc:=Real.hasDerivAt_cos u
  obtain ⟨su,cu⟩:=sc_pos hu
  have nz : 0<1+Real.cos u := by positivity
  have half : Real.sin u^2/(1+Real.cos u)=1-Real.cos u := by
    apply (div_eq_iff nz.ne').mpr
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have identity : 8*(Real.sin u*Real.cos u)*otherSlope h u =
      Real.cos u-(Real.cos u)^2+(Real.sin u)^2-h := by
    calc
      _=Real.cos u*(Real.sin u^2/(1+Real.cos u))-h*(Real.cos u)^2+
        (1-h)*(Real.sin u)^2 := by
          unfold otherSlope
          field_simp [nz.ne',su.ne',cu.ne']
      _=_ := by rw [half];linear_combination -h * (Real.sin_sq_add_cos_sq u)
  have d:=((hs.mul ((hasDerivAt_const u (1:ℝ)).sub hc)).add
    (((hasDerivAt_const u Real.pi).sub (hasDerivAt_id u)).const_mul h)).sub
    (((hs.pow 2).const_mul 4).const_mul b)
  rw [mul_sub,identity]
  convert d using 1 <;> try rfl
  simp only [Pi.sub_apply]
  ring

/-- Subtracting any affine squared-chord price still leaves the maximum
supplementary charge at one of the two endpoints of a feasible subinterval.
This applies also to intervals truncated by the diameter. -/
theorem obtuse_affine_endpoints {h a v b : ℝ} (price : ℝ) (hp : h∈Set.Icc (0:ℝ) 1)
    (ha : 0≤a) (av : a≤v) (vb : v≤b) (hb : b≤1) :
    obtuse v h-price*(4*v^2) ≤ max (obtuse a h-price*(4*a^2)) (obtuse b h-price*(4*b^2)) := by
  rcases eq_or_lt_of_le av with eq|lt
  · subst v;exact le_max_left _ _
  rcases eq_or_lt_of_le vb with eq|gt
  · subst v;exact le_max_right _ _
  let A:=Real.arcsin a
  let U:=Real.arcsin v
  let B:=Real.arcsin b
  have a0 : 0≤A := Real.arcsin_nonneg.mpr ha
  have b1 : B≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have au : A<U := Real.arcsin_lt_arcsin (by linarith only [ha]) lt (gt.le.trans hb)
  have ub : U<B := Real.arcsin_lt_arcsin (by linarith only [ha,lt]) gt hb
  have inner : U∈Set.Ioo (0:ℝ) (Real.pi/2) := ⟨a0.trans_lt au,ub.trans_le b1⟩
  have express (x : ℝ) (lo : 0≤x) (hi : x≤1) :
      otherResidual h price (Real.arcsin x)=obtuse x h-price*(4*x^2) := by
    simp only [otherResidual,obtuse,Real.cos_arcsin,Real.sin_arcsin (by linarith only [lo]) hi]
  have cont : Continuous (otherResidual h price) := by unfold otherResidual;fun_prop
  rw [←express v (ha.trans lt.le) (gt.le.trans hb),←express a ha (lt.le.trans (gt.le.trans hb)),
    ←express b (ha.trans (lt.le.trans gt.le)) hb]
  change otherResidual h price U≤max (otherResidual h price A) (otherResidual h price B)
  by_cases left : otherSlope h U≤price
  · apply le_trans _ (le_max_left _ _)
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc A U) cont.continuousOn
      (f':=fun x=>8*(Real.sin x*Real.cos x)*(otherSlope h x-price)) _ _
      (Set.mem_Icc.mpr ⟨le_rfl,au.le⟩) (Set.mem_Icc.mpr ⟨au.le,le_rfl⟩) au.le
    · intro x hx;rw [interior_Icc] at hx
      exact (other_deriv h price ⟨a0.trans_lt hx.1,hx.2.trans inner.2⟩).hasDerivWithinAt
    · intro x hx;rw [interior_Icc] at hx
      have ix : x∈Set.Ioo (0:ℝ) (Real.pi/2) := ⟨a0.trans_lt hx.1,hx.2.trans inner.2⟩
      obtain ⟨sx,cx⟩:=sc_pos ix
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr ((other_monotone hp ix inner hx.2.le).trans left))
  · apply le_trans _ (le_max_right _ _)
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc U B) cont.continuousOn
      (f':=fun x=>8*(Real.sin x*Real.cos x)*(otherSlope h x-price)) _ _
      (Set.mem_Icc.mpr ⟨le_rfl,ub.le⟩) (Set.mem_Icc.mpr ⟨ub.le,le_rfl⟩) ub.le
    · intro x hx;rw [interior_Icc] at hx
      exact (other_deriv h price ⟨inner.1.trans hx.1,hx.2.trans_le b1⟩).hasDerivWithinAt
    · intro x hx;rw [interior_Icc] at hx
      have ix : x∈Set.Ioo (0:ℝ) (Real.pi/2) := ⟨inner.1.trans hx.1,hx.2.trans_le b1⟩
      obtain ⟨sx,cx⟩:=sc_pos ix
      exact mul_nonneg (by positivity)
        (sub_nonneg.mpr ((le_of_not_ge left).trans (other_monotone hp inner ix hx.1.le)))

/-- Whole physical range of the scaled half-chord for this very face. -/
theorem halfChord_range {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {i j : Fin D.B} {f : D.Face} {s : Fin D.m} {δ γ : ℝ} (X : Reading D i j f s δ γ) :
    halfChord D i j∈Set.Icc (0:ℝ) 1 := by
  refine ⟨X.halfChord_pos.le,(sq_le_sq₀ X.halfChord_pos.le zero_le_one).mp ?_⟩
  linarith only [X.halfChord_sq,X.feasible.chord_bounds.2]

def offset (h u : ℝ) : ℝ :=
  Real.sin u*(1+Real.cos u)+h*u-slope h u*(4*(Real.sin u)^2)

def factor (b δ : ℝ) : ℝ := Real.sin δ-4*b*(1-Real.cos δ)

theorem factor_nonneg_of_bound {b δ : ℝ} (sb : b≤11/16)
    (range : δ∈Set.Icc (0:ℝ) (2/3)) : 0≤factor b δ := by
  have cosn := sub_nonneg.mpr (Real.cos_le_one δ)
  have co := Real.one_sub_sq_div_two_le_cos (x:=δ)
  have sinLow := Real.sin_ge_sub_cube range.1
  have d2 := mul_nonneg range.1 (sub_nonneg.mpr range.2)
  have d3 := mul_nonneg d2 (show 0≤2/3+δ by linarith only [range.1])
  have prod := mul_le_mul_of_nonneg_right sb cosn
  unfold factor
  linarith only [co,sinLow,d2,d3,prod,range.1]

/-- Every reference used by the ordinary and ear tables has squared chord
at least one. The common angular factor is nonnegative for every shell price
in their grid and every gap up to two thirds of a radian. -/
theorem factor_nonneg {h u δ : ℝ} (hp : h∈Set.Icc (-1:ℝ) (3/4))
    (hu : u∈Set.Ioo 0 (Real.pi/2)) (ref : 1/2≤Real.sin u)
    (range : δ∈Set.Icc (0:ℝ) (2/3)) : 0≤factor (slope h u) δ := by
  obtain ⟨su,cu⟩:=sc_pos hu
  have cot : Real.cos u/Real.sin u≤2 :=
    (div_le_iff₀ su).mpr (by linarith only [Real.cos_le_one u,ref])
  have inv : 1/(8*Real.sin u)≤1/4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [ref])
  have pos := mul_nonneg (show 0≤(1-h)/8 by linarith only [hp.2]) (div_nonneg su.le cu.le)
  have mul := mul_le_mul_of_nonneg_left cot (show 0≤(1+h)/8 by linarith only [hp.1])
  have sb : slope h u≤11/16 := by unfold slope;linarith only [inv,mul,pos,hp.2]
  exact factor_nonneg_of_bound sb range

def lowerAcute (p V b a δ : ℝ) : ℝ :=
  let W:=factor b δ
  let base:=p*W/2-a
  min base (base+V*(9/8*W-b))

/-- Eliminate the two physical endpoint radii against the common squared
chord. The sign of the spread coefficient is allowed to change inside an
interval enclosure. Both endpoint payments use the same angular factor. -/
theorem acute_cost {P v z δ γ h u w p V : ℝ} (dom : Domain P v z δ γ)
    (hp : h∈Set.Icc (-1:ℝ) 1) (hu : u∈Set.Ioo 0 (Real.pi/2))
    (hw : w∈Set.Icc (0:ℝ) 1) (square : 4*w^2=z)
    (radial : p≤(DiskCovering.N24.Lower.B16.OriginalRadialProduct.root comparisonRadius γ/comparisonRadius)^2)
    (spread : v≤V) (nonnegative : 0≤factor (slope h u) δ) :
    lowerAcute p V (slope h u) (offset h u) δ ≤ P*Real.sin δ/2-acute w h := by
  let b:=slope h u
  let a:=offset h u
  let W:=factor b δ
  have prof := acute_tangent hp hu hw
  have tangent : acute w h ≤ a+b*z := by
    dsimp only [a,b,offset]
    rw [←square]
    linarith only [prof]
  have R : p+9/4*v≤P := by linarith only [radial,dom.product_bound]
  have H:=mul_le_mul_of_nonneg_right R nonnegative
  have bound : p*W/2-a+v*(9/8*W-b) ≤ P*Real.sin δ/2-acute w h := by
    change (p+9/4*v)*W≤P*W at H
    have eq : P*Real.sin δ/2-(a+b*z)=P*W/2-a-b*v := by
      rw [dom.chord]
      dsimp [W,factor]; ring
    calc
      _ ≤ P*Real.sin δ/2-(a+b*z) := by rw [eq];linarith only [H]
      _ ≤ _ := sub_le_sub_left tangent _
  apply le_trans _ bound
  change min (p*W/2-a) (p*W/2-a+V*(9/8*W-b)) ≤ _
  rcases le_total 0 (9/8*W-b) with pos|neg
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg dom.spread_bounds.1 pos))
  · exact (min_le_right _ _).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonpos_right spread neg))

/-- Refining the chord cap after a radial lower bound clips the admissible
spread on the same angle box. The estimate remains valid for boxes meeting
the diameter or the zero-spread boundary. -/
theorem spread_clip {P v z δ γ p q : ℝ} (dom : Domain P v z δ γ)
    (radial : p≤(DiskCovering.N24.Lower.B16.OriginalRadialProduct.root comparisonRadius γ/comparisonRadius)^2)
    (p0 : 0≤p) (q0 : 0≤q) (gap : q≤2*(1-Real.cos δ)) :
    p*q≤4 ∧ v≤(4-p*q)/(1+9/4*q) := by
  have Pbase : p+9/4*v≤P := by linarith only [radial,dom.product_bound]
  have P0 : 0≤P := by linarith only [Pbase,p0,dom.spread_bounds.1]
  have cb:=mul_le_mul_of_nonneg_left gap P0
  have L:=mul_le_mul_of_nonneg_right Pbase q0
  have E : p*q+(1+9/4*q)*v≤4 := by linarith only [L,cb,dom.chord,dom.chord_bounds.2]
  have den : 0<1+9/4*q := by positivity
  refine ⟨?_,(le_div_iff₀ den).mpr (by linarith only [E])⟩
  linarith only [E,mul_nonneg den.le dom.spread_bounds.1]

/-- Rational enclosures may round the tangent slope and intercept upwards.
The squared chord is nonnegative throughout. The scalar certificate uses
the original radial floor, the clipped spread, and the ordinary diameter. -/
theorem cell_cost {P v z δ γ w h u p ql qh s a b V line : ℝ} (dom : Domain P v z δ γ)
    (price : h∈Set.Icc (-1:ℝ) 1) (angle : u∈Set.Ioo 0 (Real.pi/2)) (hw : w∈Set.Icc (0:ℝ) 1)
    (square : 4*w^2=z) (radial : p≤(DiskCovering.N24.Lower.B16.OriginalRadialProduct.root comparisonRadius γ/comparisonRadius)^2)
    (angleRange : δ∈Set.Icc (0:ℝ) (2/3)) (priceBound : b≤11/16) (pp : 0≤p) (ql0 : 0≤ql) (qlb : ql≤2*(1-Real.cos δ)) (qhb : 2*(1-Real.cos δ)≤qh)
    (s0 : 0≤s) (ls : s≤Real.sin δ) (hb : slope h u≤b) (ha : offset h u≤a)
    (vmax : min (4/5) ((4-p*ql)/(1+9/4*ql))≤V)
    (valid : let m:=max 0 (s/2-max (b*ql) (b*qh))
      line≤p*m-a ∧ line≤p*m-a+V*(9/4*m-b) ∧
        (0<h → line≤p*s/2-max (h*Real.pi) (1+h*Real.pi/2) ∨ line≤P*Real.sin δ/2-obtuse w h)) :
    line≤P*Real.sin δ/2-max (acute w h) (obtuse w h) := by
  let q:=2*(1-Real.cos δ)
  let m:=max 0 (s/2-max (b*ql) (b*qh))
  obtain ⟨beg,last,blunt⟩:=valid
  have mn : 0≤m:=le_max_left _ _
  change line≤p*m-a at beg
  change line≤p*m-a+V*(9/4*m-b) at last
  have cap:=spread_clip dom radial pp ql0 qlb
  have vV : v≤V := (le_min dom.spread_bounds.2 cap.2).trans vmax
  have Pbase : p+9/4*v≤P := by linarith only [radial,dom.product_bound]
  have P0 : 0≤P := by linarith only [Pbase,pp,dom.spread_bounds.1]
  have Pp : p≤P := by linarith only [Pbase,dom.spread_bounds.1]
  have slopeBound : b*q≤max (b*ql) (b*qh) := by
    rcases le_total b 0 with neg|pos
    · exact (mul_le_mul_of_nonpos_left qlb neg).trans (le_max_left _ _)
    · exact (mul_le_mul_of_nonneg_left qhb pos).trans (le_max_right _ _)
  have costFactor : m≤Real.sin δ/2-b*q := by
    apply max_le
    · have F:=factor_nonneg_of_bound priceBound angleRange
      unfold factor at F
      dsimp only [q];linarith only [F]
    · linarith only [ls,slopeBound]
  have sharp := acute_tangent price angle hw
  have tan : acute w h≤a+b*z := by
    have hbz:=mul_le_mul_of_nonneg_right hb dom.chord_bounds.1
    unfold offset at ha
    rw [←square] at hbz ⊢
    linarith only [ha,hbz,sharp]
  have eq : P*Real.sin δ/2-(a+b*z)=P*(Real.sin δ/2-b*q)-a-b*v := by
    rw [dom.chord]
    dsimp [q];ring
  have lower : line≤p*m-a+v*(9/4*m-b) := by
    rcases le_total 0 (9/4*m-b) with plus|minus
    · exact beg.trans (le_add_of_nonneg_right (mul_nonneg dom.spread_bounds.1 plus))
    · exact last.trans (add_le_add (le_refl _) (mul_le_mul_of_nonpos_right vV minus))
  have bound : line≤P*Real.sin δ/2-acute w h := by
    apply le_trans _ (sub_le_sub_left tan _)
    rw [eq]
    linarith only [lower,mul_le_mul_of_nonneg_right Pbase mn,mul_le_mul_of_nonneg_left costFactor P0]
  rcases le_total (obtuse w h) (acute w h) with o|t
  · rwa [max_eq_left o]
  rw [max_eq_right t]
  by_cases neg : h≤0
  · exact bound.trans (sub_le_sub_left (obtuse_le_acute neg hw) _)
  · have sP:=mul_le_mul_of_nonneg_left ls P0
    have small:=mul_le_mul_of_nonneg_right Pp s0
    rcases blunt (lt_of_not_ge neg) with coarse|exactPrice
    · linarith only [coarse,sP,small,obtuse_endpoints h hw]
    · exact exactPrice

/-- A certified cut uses both square-chord branches with the same original
face and pays its actual corner. Separate reference angles may be tried for
the acute price. For nonpositive weights the acute price alone suffices. -/
theorem original_cost {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {i j : Fin D.B} {f : D.Face} {s : Fin D.m} {δ γ h u p V : ℝ}
    (X : Reading D i j f s δ γ) (hp : h∈Set.Icc (-1:ℝ) 1) (hu : u∈Set.Ioo 0 (Real.pi/2))
    (radial : p≤(DiskCovering.N24.Lower.B16.OriginalRadialProduct.root comparisonRadius γ/comparisonRadius)^2)
    (spread : spread D i j≤V) (ws : 0≤factor (slope h u) δ) (sd : 0≤Real.sin δ) :
    let sharp:=lowerAcute p V (slope h u) (offset h u) δ
    let blunt:=p*Real.sin δ/2-max (h*Real.pi) (1+h*Real.pi/2)
    (if h≤0 then sharp else min sharp blunt) ≤
      (cross (Minimality.B13OwnerArea.p D i) (Minimality.B13OwnerArea.p D j)/2-
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)/comparisonRadius^2-h*B13.OriginalTriangle.corner f s := by
  have chord := halfChord_range X
  have A:=acute_cost X.feasible hp hu chord
    (show 4*(halfChord D i j)^2=distance D i j by linarith only [X.halfChord_sq])
    radial spread ws
  apply le_trans _ (X.charged h)
  split
  · rename_i hneg
    rw [max_eq_left (obtuse_le_acute hneg chord)]
    exact A
  · have P : p≤product D i j := by
      linarith only [radial,X.feasible.product_bound,X.feasible.spread_bounds.1]
    have B:=sub_le_sub (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right P sd) (by norm_num : (0:ℝ)≤2))
      (obtuse_endpoints h chord)
    rcases le_total (obtuse (halfChord D i j) h) (acute (halfChord D i j) h) with le|le
    · rw [max_eq_left le];exact (min_le_left _ _).trans A
    · rw [max_eq_right le];exact (min_le_right _ _).trans B

end
end DiskCovering.N24.Lower.B16.ChordSupport
