module

public import DiskCovering.N23.Lower.Geometry.EarCurvature

@[expose] public section

/-! The common-chord envelope used by the two adjacent ears.  Both endpoint
radii share one chord-angle variable.  Its global supporting plane follows
from the already proved J curvature and an exact two-variable AM--GM identity.
There is no independent maximization of the two ends of the chord. -/

namespace DiskCovering.N23.Lower.Geometry.EarJointEnvelope
open Root (U)
open Energy.SupportCapacity
open scoped BigOperators
noncomputable section

def X (a : ℝ) : ℝ := radialT U a-2
def logFirst (a : ℝ) : ℝ := radialFirst U a/X a
def logSecond (a : ℝ) : ℝ := radialSecond U a/X a-(logFirst a)^2
def meanRadius (a b : ℝ) : ℝ := Real.sqrt (X a*X b)
def phi (η R : ℝ) : ℝ := (1+η^2-1/R^2-η^2*R^2)/(1-η^2)
def commonChord (a b u : ℝ) : ℝ :=
  Real.arcsin (Real.sin (Real.pi*u)/meanRadius a b)/Real.pi
def joint (η a b : ℝ) : ℝ := envelopeProfile .J η (meanRadius a b+2)
def hFirst (η R : ℝ) : ℝ := pricedFirst 2 1 η (R+2)*R
def first (η a b v w : ℝ) : ℝ :=
  hFirst η (meanRadius a b)/2*(logFirst a*v+logFirst b*w)
def second (η a b v w : ℝ) : ℝ :=
  hFirst η (meanRadius a b)/2*
    (logSecond a*v^2+logSecond b*w^2-
      (logFirst a*v+logFirst b*w)^2/(2*phi η (meanRadius a b)))
def firstLeft (η a b : ℝ) : ℝ := hFirst η (meanRadius a b)/2*logFirst a
def firstRight (η a b : ℝ) : ℝ := hFirst η (meanRadius a b)/2*logFirst b

theorem X_bounds {a : ℝ} (ha : a ∈ physicalDomain U) : 1 < X a ∧ X a < 2 := by
  have h := DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  dsimp [X]
  constructor <;> linarith [h.2.1,h.2.2.1]

theorem mean_bounds {a b : ℝ} (ha : a ∈ physicalDomain U)
    (hb : b ∈ physicalDomain U) :
    1 < meanRadius a b ∧ meanRadius a b < 2 ∧ meanRadius a b^2=X a*X b := by
  obtain ⟨hx,hx2⟩ := X_bounds ha
  obtain ⟨hy,hy2⟩ := X_bounds hb
  have hp : 0 < X a*X b := mul_pos (by linarith) (by linarith)
  have hsq : meanRadius a b^2=X a*X b := Real.sq_sqrt hp.le
  have hR : 0 ≤ meanRadius a b := Real.sqrt_nonneg _
  have hlo : 1 < X a*X b := by nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]
  have hhi : X a*X b < 4 := by nlinarith [mul_pos (sub_pos.mpr hx2) (by linarith : 0 < X b)]
  exact ⟨nonneg_lt_of_sq_lt (by norm_num) hR (by nlinarith),
    nonneg_lt_of_sq_lt hR (by norm_num) (by nlinarith),hsq⟩

theorem price_bounds {η R : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (3/10))
    (hR : 1 < R) (hR2 : R < 2) :
    0 < 1-η^2 ∧ 0 < R^2-1 ∧ 0 < 1-η^2*R^2 ∧ η*R < 1 := by
  have hR0 : 0 < R := by linarith
  have hη2 : η^2 ≤ 9/100 := by nlinarith [hη.1,hη.2]
  have hp : η*R < 1 := by nlinarith [mul_nonneg hη.1 (sub_nonneg.mpr hR2.le)]
  have hηR : 0 ≤ η*R := mul_nonneg hη.1 hR0.le
  have hprod := mul_pos (show 0 < 1-η*R by linarith)
    (show 0 < 1+η*R by linarith)
  exact ⟨by linarith,by nlinarith,by nlinarith,hp⟩

theorem phi_product {η R : ℝ} (hR : R ≠ 0) :
    phi η R = (R^2-1)*(1-η^2*R^2)/(R^2*(1-η^2)) := by
  unfold phi
  by_cases hη : 1-η^2=0
  · simp [hη]
  · field_simp [hR,hη]
    ring

theorem phi_pos {η R : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (3/10))
    (hR : 1 < R) (hR2 : R < 2) : 0 < phi η R := by
  obtain ⟨hη2,hR1,hQ,_⟩ := price_bounds hη hR hR2
  rw [phi_product (by linarith : R ≠ 0)]
  exact div_pos (mul_pos hR1 hQ)
    (mul_pos (sq_pos_of_pos (by linarith : 0 < R)) hη2)

/-- Logarithmic derivative ratio, proved by a rational identity. -/
theorem ratio_identity {η R : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (3/10))
    (hR : 1 < R) (hR2 : R < 2) :
    (R*pricedRatio 2 1 η (R+2)-1)*phi η R=1 := by
  obtain ⟨hη2,hR1,hQ,_⟩ := price_bounds hη hR hR2
  rw [phi_product (by linarith : R ≠ 0)]
  unfold pricedRatio comparisonB
  simp only [add_sub_cancel_right]
  field_simp [hη2.ne',show 1-R^2*η^2 ≠ 0 by rw [mul_comm]; exact hQ.ne',hR1.ne',
    show R ≠ 0 by linarith]
  ring

/-- The only two-variable curvature inequality.  Its defect is a sum of
squares, so it applies on the full physical square. -/
theorem phi_mean {η R X₀ Y₀ : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (3/10))
    (hx : 0 < X₀) (hy : 0 < Y₀) (_hR : 0 < R) (hR2 : R^2=X₀*Y₀) :
    phi η X₀+phi η Y₀ ≤ 2*phi η R := by
  have hden : 0 < 1-η^2 := by nlinarith [hη.1,hη.2]
  have hid : 2*phi η R-phi η X₀-phi η Y₀ =
      ((1/X₀-1/Y₀)^2+η^2*(X₀-Y₀)^2)/(1-η^2) := by
    unfold phi
    rw [hR2]
    field_simp [hx.ne',hy.ne',hden.ne']
    ring
  have hp : 0 ≤ ((1/X₀-1/Y₀)^2+η^2*(X₀-Y₀)^2)/(1-η^2) := by positivity
  linarith only [hid,hp]

theorem logFirst_pos {a : ℝ} (ha : a ∈ Set.Ioo 0 (maxArc U)) : 0 < logFirst a :=
  div_pos (DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha).2.2
    (by linarith [(X_bounds ⟨ha.1.le,ha.2.le⟩).1])

theorem logSecond_ratio {a : ℝ} (ha : a ∈ Set.Ioo 0 (maxArc U)) :
    logSecond a=(logFirst a)^2*(X a*radialRatio (radialT U a) (radialK U a)-1) := by
  have hx : X a ≠ 0 := by linarith [(X_bounds ⟨ha.1.le,ha.2.le⟩).1]
  unfold logSecond logFirst
  rw [DiskCovering.N23.Lower.Geometry.EarCurvature.radialSecond_eq_ratio ha]
  field_simp [hx]

theorem log_curvature {η a : ℝ} (ha : a ∈ Set.Ioo 0 (maxArc U))
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    0 < logSecond a ∧ (logFirst a)^2 ≤ phi η (X a)*logSecond a := by
  obtain ⟨hx,hx2⟩ := X_bounds ⟨ha.1.le,ha.2.le⟩
  have hφ := phi_pos hη hx hx2
  have hi := ratio_identity hη hx hx2
  have hc := DiskCovering.N23.Lower.Geometry.EarCurvature.price_comparison .J ha hη
  simp only [Energy.SupportCapacity.PricedKind.shift,priceFactor,Nat.cast_ofNat,one_pow] at hc
  have hcancel : X a+2=radialT U a := by unfold X; ring
  rw [hcancel] at hi
  have hm := mul_lt_mul_of_pos_left hc (show 0 < X a by linarith)
  have hmp := mul_lt_mul_of_pos_right (show
      X a*pricedRatio 2 1 η (radialT U a)-1 <
      X a*radialRatio (radialT U a) (radialK U a)-1 by linarith) hφ
  have hlarge : 1 < phi η (X a)*(X a*radialRatio (radialT U a) (radialK U a)-1) := by
    nlinarith only [hi,hmp]
  have hs := sq_pos_of_pos (logFirst_pos ha)
  have hh := mul_lt_mul_of_pos_left hlarge hs
  rw [logSecond_ratio ha]
  have hpos : 0 < X a*radialRatio (radialT U a) (radialK U a)-1 := by
    by_contra hn
    have hn' := mul_nonpos_of_nonneg_of_nonpos hφ.le (le_of_not_gt hn)
    linarith only [hlarge,hn']
  exact ⟨mul_pos hs hpos,by nlinarith only [hh]⟩

theorem hasDerivAt_X {a : ℝ} (ha : a ∈ Set.Ico 0 (maxArc U)) :
    HasDerivAt X (radialFirst U a) a :=
  (Energy.SupportCapacity.hasDerivAt_radialT DiskCovering.N23.Lower.Geometry.EarCurvature.upper_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)).sub_const 2

theorem hasDerivAt_logFirst {a : ℝ} (ha : a ∈ Set.Ico 0 (maxArc U)) :
    HasDerivAt logFirst (logSecond a) a := by
  have hx : X a ≠ 0 := by linarith [(X_bounds ⟨ha.1,ha.2.le⟩).1]
  have hd := (Energy.SupportCapacity.hasDerivAt_radialFirst DiskCovering.N23.Lower.Geometry.EarCurvature.upper_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)).div (hasDerivAt_X ha) hx
  convert hd using 1 <;> try rfl
  unfold logSecond logFirst
  field_simp [hx]

private theorem sqrt_derivative_identity {R X₀ Y₀ u v : ℝ}
    (hR : R ≠ 0) (hx : X₀ ≠ 0) (hy : Y₀ ≠ 0) (hsq : R^2=X₀*Y₀) :
    (u*Y₀+X₀*v)/(2*R)=R/2*(u/X₀+v/Y₀) := by
  have he : R=X₀*Y₀/R := (eq_div_iff hR).mpr (by nlinarith only [hsq])
  conv_rhs => rw [he]
  field_simp [hR,hx,hy]

theorem hasDerivAt_mean_comp {a b : ℝ → ℝ} {s v w : ℝ}
    (ha : HasDerivAt a v s) (hb : HasDerivAt b w s)
    (haD : a s ∈ Set.Ico 0 (maxArc U)) (hbD : b s ∈ Set.Ico 0 (maxArc U)) :
    HasDerivAt (fun t => meanRadius (a t) (b t))
      (meanRadius (a s) (b s)/2*(logFirst (a s)*v+logFirst (b s)*w)) s := by
  have hx := (X_bounds ⟨haD.1,haD.2.le⟩).1
  have hy := (X_bounds ⟨hbD.1,hbD.2.le⟩).1
  obtain ⟨hR,_,hR2⟩ := mean_bounds ⟨haD.1,haD.2.le⟩ ⟨hbD.1,hbD.2.le⟩
  have hxa := (hasDerivAt_X haD).comp s ha
  have hxb := (hasDerivAt_X hbD).comp s hb
  have hd := (hxa.mul hxb).sqrt
    (ne_of_gt (mul_pos (by linarith : 0 < X (a s)) (by linarith : 0 < X (b s))))
  convert hd using 1 <;> try rfl
  change meanRadius (a s) (b s)/2*(logFirst (a s)*v+logFirst (b s)*w)=
    (radialFirst U (a s)*v*X (b s)+X (a s)*(radialFirst U (b s)*w))/(2*meanRadius (a s) (b s))
  rw [sqrt_derivative_identity (by linarith : meanRadius (a s) (b s) ≠ 0)
    (by linarith : X (a s) ≠ 0) (by linarith : X (b s) ≠ 0) hR2]
  unfold logFirst
  ring

theorem hFirst_neg {η R : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (3/10))
    (hR : 1 < R) (hR2 : R < 2) : hFirst η R < 0 := by
  have hQ := (price_bounds hη hR hR2).2.2.1
  have hp : pricedFirst 2 1 η (R+2) < 0 := pricedFirst_neg
    (by simpa only [add_sub_cancel_right] using hR)
    (by simpa only [add_sub_cancel_right] using hQ)
  exact mul_neg_of_neg_of_pos hp (by linarith)

theorem hasDerivAt_hFirst {η R : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (3/10))
    (hR : 1 < R) (hR2 : R < 2) :
    HasDerivAt (hFirst η) (-hFirst η R/(R*phi η R)) R := by
  have hQ := (price_bounds hη hR hR2).2.2.1
  have hp := (hasDerivAt_pricedFirst
    (show 1 < R+2-2 by linarith) (show 0 < 1-η^2*(R+2-2)^2 by simpa using hQ)).comp R
      ((hasDerivAt_id R).add_const 2)
  have hd := hp.mul (hasDerivAt_id R)
  have hφ := phi_pos hη hR hR2
  have hi := ratio_identity hη hR hR2
  have he : pricedSecond 2 1 η (R+2)*R+pricedFirst 2 1 η (R+2) =
      -hFirst η R/(R*phi η R) := by
    unfold pricedSecond hFirst
    apply (eq_div_iff (mul_ne_zero (by linarith : R ≠ 0) hφ.ne')).mpr
    linear_combination -pricedFirst 2 1 η (R+2)*R*hi
  convert hd using 1 <;> try rfl
  simpa using he.symm

theorem hasDerivAt_joint_comp {a b : ℝ → ℝ} {η s v w : ℝ}
    (ha : HasDerivAt a v s) (hb : HasDerivAt b w s)
    (haD : a s ∈ Set.Ico 0 (maxArc U)) (hbD : b s ∈ Set.Ico 0 (maxArc U))
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    HasDerivAt (fun t => joint η (a t) (b t)) (first η (a s) (b s) v w) s := by
  obtain ⟨hR,hR2,_⟩ := mean_bounds ⟨haD.1,haD.2.le⟩ ⟨hbD.1,hbD.2.le⟩
  have hp := (price_bounds hη hR hR2).2.2.2
  have hd := (hasDerivAt_envelopeProfile .J (show 3 < meanRadius (a s) (b s)+2 by linarith)
    hη.1 (by simpa using hp)).comp s ((hasDerivAt_mean_comp ha hb haD hbD).add_const 2)
  convert hd using 1 <;> try rfl
  simp only [first,hFirst,Energy.SupportCapacity.PricedKind.shift,priceFactor,Nat.cast_ofNat,one_pow]
  ring

theorem hasDerivAt_first_comp {a b : ℝ → ℝ} {η s v w : ℝ}
    (ha : HasDerivAt a v s) (hb : HasDerivAt b w s)
    (haD : a s ∈ Set.Ico 0 (maxArc U)) (hbD : b s ∈ Set.Ico 0 (maxArc U))
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    HasDerivAt (fun t => first η (a t) (b t) v w) (second η (a s) (b s) v w) s := by
  obtain ⟨hR,hR2,_⟩ := mean_bounds ⟨haD.1,haD.2.le⟩ ⟨hbD.1,hbD.2.le⟩
  have hφ := phi_pos hη hR hR2
  have hh := (hasDerivAt_hFirst hη hR hR2).comp s (hasDerivAt_mean_comp ha hb haD hbD)
  have hz := (((hasDerivAt_logFirst haD).comp s ha).mul_const v).add
    (((hasDerivAt_logFirst hbD).comp s hb).mul_const w)
  have hd := (hh.div_const 2).mul hz
  convert hd using 1 <;> try rfl
  unfold second
  simp only [Function.comp_apply,Pi.add_apply]
  field_simp [hφ.ne',show meanRadius (a s) (b s) ≠ 0 by linarith]
  ring

private theorem weighted_two {A B x y v w : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (x*v+y*w)^2 ≤ (x^2/A+y^2/B)*(A*v^2+B*w^2) := by
  have hid : ((x^2/A+y^2/B)*(A*v^2+B*w^2)-(x*v+y*w)^2)*(A*B) =
      (B*x*w-A*y*v)^2 := by
    field_simp [hA.ne',hB.ne']
    ring
  have hp : 0 ≤ ((x^2/A+y^2/B)*(A*v^2+B*w^2)-(x*v+y*w)^2)*(A*B) := by
    rw [hid]
    exact sq_nonneg _
  by_contra hn
  have hd : (x^2/A+y^2/B)*(A*v^2+B*w^2)-(x*v+y*w)^2 < 0 := by linarith
  have hneg := mul_neg_of_neg_of_pos hd (mul_pos hA hB)
  linarith only [hp,hneg]

theorem second_nonpos {η a b v w : ℝ}
    (ha : a ∈ Set.Ioo 0 (maxArc U)) (hb : b ∈ Set.Ioo 0 (maxArc U))
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) : second η a b v w ≤ 0 := by
  obtain ⟨hA,hx⟩ := log_curvature ha hη
  obtain ⟨hB,hy⟩ := log_curvature hb hη
  obtain ⟨hR,hR2,hRsq⟩ := mean_bounds ⟨ha.1.le,ha.2.le⟩ ⟨hb.1.le,hb.2.le⟩
  have hφ := phi_pos hη hR hR2
  have hm := phi_mean hη
    (show 0 < X a by linarith [(X_bounds ⟨ha.1.le,ha.2.le⟩).1])
    (show 0 < X b by linarith [(X_bounds ⟨hb.1.le,hb.2.le⟩).1])
    (show 0 < meanRadius a b by linarith) hRsq
  have hrat : logFirst a^2/logSecond a+logFirst b^2/logSecond b ≤
      2*phi η (meanRadius a b) := by
    have hx' := (div_le_iff₀ hA).mpr hx
    have hy' := (div_le_iff₀ hB).mpr hy
    linarith
  have hc := weighted_two (v := v) (w := w) (x := logFirst a) (y := logFirst b) hA hB
  have hsum : 0 ≤ logSecond a*v^2+logSecond b*w^2 := by positivity
  have hh := mul_le_mul_of_nonneg_right hrat hsum
  have hquot : (logFirst a*v+logFirst b*w)^2/(2*phi η (meanRadius a b)) ≤
      logSecond a*v^2+logSecond b*w^2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*phi η (meanRadius a b))).mpr
    nlinarith only [hc,hh]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (hFirst_neg hη hR hR2).le (by norm_num)) (sub_nonneg.mpr hquot)

def segment (a b t : ℝ) : ℝ := a+t*(b-a)

theorem segment_closed {a b t : ℝ} (ha : a ∈ physicalDomain U)
    (hb : b ∈ physicalDomain U) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segment a b t ∈ physicalDomain U := by
  have h := (convex_Icc (0 : ℝ) (maxArc U)) ha hb
    (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (by ring : 1-t+t=1)
  have heq : segment a b t = (1-t)•a+t•b := by
    simp only [segment,smul_eq_mul]
    ring
  rw [heq]
  exact h

theorem segment_interior {a b t : ℝ} (ha : a ∈ Set.Ioo 0 (maxArc U))
    (hb : b ∈ physicalDomain U) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    segment a b t ∈ Set.Ioo 0 (maxArc U) := by
  have h0 := mul_pos (show 0 < 1-t by linarith [ht.2]) ha.1
  have h1 := mul_pos (show 0 < 1-t by linarith [ht.2]) (sub_pos.mpr ha.2)
  have h2 := mul_nonneg ht.1 hb.1
  have h3 := mul_nonneg ht.1 (sub_nonneg.mpr hb.2)
  dsimp [segment]
  constructor <;> nlinarith

theorem hasDerivAt_segment (a b t : ℝ) : HasDerivAt (segment a b) (b-a) t := by
  convert ((hasDerivAt_id t).mul_const (b-a)).const_add a <;>
    first | rfl | exact (one_mul (b-a)).symm

theorem joint_continuous_comp {a b : ℝ → ℝ} {s η : ℝ}
    (ha : ContinuousAt a s) (hb : ContinuousAt b s)
    (haD : a s ∈ physicalDomain U) (hbD : b s ∈ physicalDomain U) (hη : 0 ≤ η) :
    ContinuousAt (fun t => joint η (a t) (b t)) s := by
  have hx := ((continuous_radialT U).continuousAt.comp ha).sub_const 2
  have hy := ((continuous_radialT U).continuousAt.comp hb).sub_const 2
  have hm : ContinuousAt (fun t => meanRadius (a t) (b t)+2) s := ((hx.mul hy).sqrt).add_const 2
  have hR := (mean_bounds haD hbD).1
  change ContinuousAt (envelopeProfile .J η ∘ fun t => meanRadius (a t) (b t)+2) s
  refine ContinuousAt.comp ?_ hm
  exact envelopeProfile_continuousAt .J (by linarith : 3 < meanRadius (a s) (b s)+2) hη

/-- A supporting plane on the entire closed physical square.  The path
starts at the actual interior tangent point, so the square-root boundary is
handled by continuity rather than a fictitious derivative there. -/
theorem joint_le_tangent {η a₀ b₀ a b : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10))
    (ha₀ : a₀ ∈ Set.Ioo 0 (maxArc U)) (hb₀ : b₀ ∈ Set.Ioo 0 (maxArc U))
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U) :
    joint η a b ≤ joint η a₀ b₀+firstLeft η a₀ b₀*(a-a₀)+firstRight η a₀ b₀*(b-b₀) := by
  let f := fun t : ℝ => joint η (segment a₀ a t) (segment b₀ b t)
  let f₁ := fun t : ℝ => first η (segment a₀ a t) (segment b₀ b t) (a-a₀) (b-b₀)
  let f₂ := fun t : ℝ => second η (segment a₀ a t) (segment b₀ b t) (a-a₀) (b-b₀)
  have hD (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :=
    And.intro (segment_interior ha₀ ha ht) (segment_interior hb₀ hb ht)
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact (joint_continuous_comp (hasDerivAt_segment a₀ a t).continuousAt
      (hasDerivAt_segment b₀ b t).continuousAt
      (segment_closed ⟨ha₀.1.le,ha₀.2.le⟩ ha ht)
      (segment_closed ⟨hb₀.1.le,hb₀.2.le⟩ hb ht) hη.1).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : HasDerivAt f (f₁ t) t := by
    exact hasDerivAt_joint_comp (hasDerivAt_segment a₀ a t) (hasDerivAt_segment b₀ b t)
      ⟨(hD t ht).1.1.le,(hD t ht).1.2⟩ ⟨(hD t ht).2.1.le,(hD t ht).2.2⟩ hη
  have hd₂ (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt f₁ (f₂ t) t := by
    exact hasDerivAt_first_comp (hasDerivAt_segment a₀ a t) (hasDerivAt_segment b₀ b t)
      ⟨(hD t ⟨ht.1.le,ht.2⟩).1.1.le,(hD t ⟨ht.1.le,ht.2⟩).1.2⟩
      ⟨(hD t ⟨ht.1.le,ht.2⟩).2.1.le,(hD t ⟨ht.1.le,ht.2⟩).2.2⟩ hη
  have hc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) hcont
      (fun t ht => (hd t (by
        have hi : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using ht
        exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
      (fun t ht => (hd₂ t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt)
    intro t ht
    have hi : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using ht
    exact second_nonpos (hD t ⟨hi.1.le,hi.2⟩).1 (hD t ⟨hi.1.le,hi.2⟩).2 hη
  have hs := hc.slope_le_of_hasDerivAt (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num : (0 : ℝ) < 1)
    (hd 0 (by norm_num))
  have hf₀ : f 0=joint η a₀ b₀ := by simp only [f,segment,zero_mul,add_zero]
  have hf₁ : f 1=joint η a b := by
    dsimp only [f,segment]
    congr 1 <;> ring
  have hfirst : f₁ 0=firstLeft η a₀ b₀*(a-a₀)+firstRight η a₀ b₀*(b-b₀) := by
    dsimp only [f₁,segment]
    simp only [zero_mul,add_zero]
    unfold first firstLeft firstRight
    ring
  rw [slope_def_field,hf₀,hf₁,hfirst] at hs
  norm_num only [sub_zero,div_one] at hs
  linarith only [hs]

theorem tangent_slopes_negative {η a b : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10))
    (ha : a ∈ Set.Ioo 0 (maxArc U)) (hb : b ∈ Set.Ioo 0 (maxArc U)) :
    firstLeft η a b < 0 ∧ firstRight η a b < 0 := by
  obtain ⟨hR,hR2,_⟩ := mean_bounds ⟨ha.1.le,ha.2.le⟩ ⟨hb.1.le,hb.2.le⟩
  have hh : hFirst η (meanRadius a b)/2 < 0 := div_neg_of_neg_of_pos (hFirst_neg hη hR hR2) (by norm_num)
  exact ⟨mul_neg_of_neg_of_pos hh (logFirst_pos ha),mul_neg_of_neg_of_pos hh (logFirst_pos hb)⟩

theorem commonChord_le_envelope {η a b u : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10))
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hu : u ∈ Set.Icc (0 : ℝ) (1/2)) : commonChord a b u-η*u ≤ joint η a b := by
  obtain ⟨hR,hR2,_⟩ := mean_bounds ha hb
  have h := envelopeProfile_maximum .J (show 3 < meanRadius a b+2 by linarith)
    hη.1 (show η*(meanRadius a b+2-2) ≤ 1 by simpa using (price_bounds hη hR hR2).2.2.2.le) u hu
  simpa only [commonChord,joint,angularCapacity,Jcore,add_sub_cancel_right] using h

theorem joint_symm (η a b : ℝ) : joint η a b=joint η b a := by
  simp only [joint,meanRadius,mul_comm]

end
end DiskCovering.N23.Lower.Geometry.EarJointEnvelope
