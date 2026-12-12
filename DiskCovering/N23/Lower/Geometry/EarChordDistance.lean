module

public import DiskCovering.N23.Lower.Geometry.EarJointGeometry

@[expose] public section

/-! A complete endpoint-distance bound for one actual chord.  The
long-chord branch retains unequal endpoint radial lower bounds.  The
short-chord branch uses the farther endpoint and the actual ray angle.
Both branches apply to the original two points and their one chord;
neither assumes that the two endpoint lower bounds are attained.

This strengthens a geometric capacity.  It is not an exclusion of a
whole N23 residual domain, and no new price certificate is asserted.
-/
namespace DiskCovering.N23.Lower.Geometry.EarChordDistance
open Root (U)
open DiskCovering.Geometry.Basic (dot length length_nonneg length_sq length_vsub_swap sqDist_eq vsub)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N23.Lower.Geometry.EarJointEnvelope
noncomputable section

/-- Monotonicity of the chord quadratic on the actual radial quadrant.
The two gradient gates are essential when the candidate cosine is
positive; simply assuming both endpoint radii are minimal is invalid. -/
theorem endpoint_quadratic_mono {a b s t c : ℝ}
    (ha : a≤s) (hb : b≤t) (hc : c≤1)
    (hga : 0≤a-c*b) (hgb : 0≤b-c*a) :
    a^2+b^2-2*c*a*b≤s^2+t^2-2*c*s*t := by
  have hu : 0≤s-a := sub_nonneg.mpr ha
  have hv : 0≤t-b := sub_nonneg.mpr hb
  have h₁ := mul_nonneg hga hu
  have h₂ := mul_nonneg hgb hv
  have h₃ := mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg hu hv)
  have h₄ := sq_nonneg ((s-a)-(t-b))
  have hid : (s^2+t^2-2*c*s*t)-(a^2+b^2-2*c*a*b)=
      2*(a-c*b)*(s-a)+2*(b-c*a)*(t-b)+
        ((s-a)-(t-b))^2+2*(1-c)*(s-a)*(t-b) := by ring
  nlinarith only [h₁,h₂,h₃,h₄,hid]

theorem chord_square (p q : Point) :
    (edgeLength p q)^2=(length p)^2+(length q)^2-
      2*length p*length q*Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p q) := by
  have h := sqDist_eq p q
  rw [←length_sq p,←length_sq q,DiskCovering.Geometry.Basic.VectorAngle.gram p q] at h
  have hlen : (edgeLength p q)^2=sqDist p q := length_sq _
  nlinarith only [h,hlen]

/-- A chord strictly shorter than one endpoint radius has an acute
view.  This can consume a shared shallow-site lens bound directly. -/
theorem viewShare_lt_quarter_of_chord_lt_endpoint {p q : Point}
    (hp : 0<length p) (hd : edgeLength p q<length q) :
    viewShare p q<1/4 := by
  have hq : 0<length q := (length_nonneg _).trans_lt hd
  have hsq : 0 < (length q-edgeLength p q)*(length q+edgeLength p q) :=
    mul_pos (sub_pos.mpr hd)
    (add_pos_of_pos_of_nonneg hq (length_nonneg (vsub p q)))
  have hdist := sqDist_eq p q
  rw [←length_sq p,←length_sq q] at hdist
  have hlen : (edgeLength p q)^2=sqDist p q := length_sq _
  have hdot : 0<dot p q := by
    nlinarith only [hdist,hlen,hsq,sq_nonneg (length p)]
  have hangle : DiskCovering.Geometry.Basic.VectorAngle.angle p q<Real.pi/2 :=
    Real.arccos_lt_pi_div_two.mpr (div_pos hdot (mul_pos hp hq))
  unfold viewShare
  apply (div_lt_iff₀ (by positivity : 0<2*Real.pi)).mpr
  linarith only [hangle]

theorem viewShare_lt_quarter_of_far {p q : Point}
    (hp : 0<length p) (hq : 2*U<length q) (hd : edgeLength p q≤2*U) :
    viewShare p q<1/4 :=
  viewShare_lt_quarter_of_chord_lt_endpoint hp (hd.trans_lt hq)

/-- An actual-point interface for a rational or analytic cosine
candidate.  All three gates concern the same chord and the same two
radial lower bounds.  No acute/obtuse branch is silently assumed. -/
theorem angle_le_arccos_of_radial_chord {p q : Point} {a b c : ℝ}
    (ha : 0<a) (hb : 0<b) (hp : a≤length p) (hq : b≤length q)
    (hc : c≤1) (hga : 0≤a-c*b) (hgb : 0≤b-c*a)
    (hd : (edgeLength p q)^2≤a^2+b^2-2*c*a*b) :
    DiskCovering.Geometry.Basic.VectorAngle.angle p q≤Real.arccos c := by
  have hp0 : 0<length p := ha.trans_le hp
  have hq0 : 0<length q := hb.trans_le hq
  have hquad := endpoint_quadratic_mono hp hq hc hga hgb
  have hactual := chord_square p q
  have hcos : c≤Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p q) := by
    have hmul : (2*length p*length q)*c≤
        (2*length p*length q)*Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p q) := by
      nlinarith only [hquad,hd,hactual]
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hangle := Real.arccos_le_arccos hcos
  rw [Real.arccos_cos (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q).1
    (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q).2] at hangle
  exact hangle

/-- If the chord is no longer than a lower bound for one endpoint's
radius, the actual view angle is acute and its sine is bounded by the
distance from that endpoint to the other endpoint's ray. -/
theorem angle_le_arcsin_far_endpoint {p q : Point} {a : ℝ}
    (ha : 0<a) (hp : a≤length p) (hq : 0<length q)
    (hd : edgeLength p q≤a) :
    DiskCovering.Geometry.Basic.VectorAngle.angle p q≤Real.arcsin (edgeLength p q/a) := by
  let θ := DiskCovering.Geometry.Basic.VectorAngle.angle p q
  have hθ := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q
  have hp0 : 0<length p := ha.trans_le hp
  have hd0 : 0≤edgeLength p q := length_nonneg _
  have hsq := mul_nonneg (sub_nonneg.mpr (hd.trans hp))
    (add_nonneg (length_nonneg p) hd0)
  have hactual := chord_square p q
  have hcos : 0≤Real.cos θ := by
    have hmul : (2*length p*length q)*0≤
        (2*length p*length q)*Real.cos θ := by
      dsimp only [θ]
      nlinarith only [hactual,hsq,sq_nonneg (length q)]
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hacute : θ≤Real.pi/2 := by
    have h := Real.arccos_le_arccos hcos
    rw [Real.arccos_cos hθ.1 hθ.2,Real.arccos_zero] at h
    exact h
  have hs : 0≤Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hcircle := congrArg (fun v : ℝ=>(length p)^2*v)
    (Real.sin_sq_add_cos_sq θ)
  have hproj : (edgeLength p q)^2=(length p*Real.sin θ)^2+
      (length q-length p*Real.cos θ)^2 := by
    dsimp only [θ] at hcircle ⊢
    nlinarith only [hactual,hcircle]
  have hlen : length p*Real.sin θ≤edgeLength p q :=
    nonneg_le_of_sq_le (mul_nonneg (length_nonneg p) hs) hd0 (by
      nlinarith only [hproj,sq_nonneg (length q-length p*Real.cos θ)])
  have hsmin := mul_le_mul_of_nonneg_right hp hs
  have hratio : Real.sin θ≤edgeLength p q/a :=
    (le_div_iff₀ ha).mpr (by nlinarith only [hsmin,hlen])
  have h := Real.arcsin_le_arcsin hratio
  rw [Real.arcsin_sin (by linarith [hθ.1,Real.pi_pos]) hacute] at h
  exact h

def chordCosine (a b d : ℝ) : ℝ := (a^2+b^2-d^2)/(2*a*b)

theorem chordCosine_identity {a b d : ℝ} (ha : a≠0) (hb : b≠0) :
    2*a*b*chordCosine a b d=a^2+b^2-d^2 := by
  unfold chordCosine
  field_simp [ha,hb]

/-- The long-chord criterion is the exact condition for both radial
gradient gates.  It includes a portion of the acute-angle domain. -/
theorem long_chord_gates {a b d : ℝ} (ha : 0<a) (hb : 0<b)
    (hlong : |a^2-b^2|≤d^2) :
    chordCosine a b d≤1 ∧ 0≤a-chordCosine a b d*b ∧
      0≤b-chordCosine a b d*a := by
  have h₁ : a^2-b^2≤d^2 := (le_abs_self _).trans hlong
  have h₂ : b^2-a^2≤d^2 := by
    have h := (neg_le_abs (a^2-b^2)).trans hlong
    nlinarith only [h]
  have hdiff : (a-b)^2≤d^2 := by
    rcases le_total a b with hab|hba
    · have h := mul_nonneg (sub_nonneg.mpr hab) ha.le
      nlinarith only [h,h₂]
    · have h := mul_nonneg (sub_nonneg.mpr hba) hb.le
      nlinarith only [h,h₁]
  have hid := chordCosine_identity (d:=d) ha.ne' hb.ne'
  refine ⟨?_,?_,?_⟩
  · unfold chordCosine
    apply (div_le_one (by positivity : 0<2*a*b)).mpr
    nlinarith only [hdiff]
  · have hm : (2*a)*0≤(2*a)*(a-chordCosine a b d*b) := by
      nlinarith only [hid,h₂]
    exact le_of_mul_le_mul_left hm (by positivity)
  · have hm : (2*b)*0≤(2*b)*(b-chordCosine a b d*a) := by
      nlinarith only [hid,h₁]
    exact le_of_mul_le_mul_left hm (by positivity)

/-- A full-domain angular bound for two positive radial lower bounds
and one upper bound for the actual chord length. -/
def radialChordAngle (a b d : ℝ) : ℝ :=
  if |a^2-b^2|≤d^2 then Real.arccos (chordCosine a b d)
  else Real.arcsin (d/max a b)

private theorem edgeLength_swap (p q : Point) : edgeLength p q=edgeLength q p :=
  length_vsub_swap p q

theorem angle_le_radialChordAngle {p q : Point} {a b d : ℝ}
    (ha : 0<a) (hb : 0<b) (hp : a≤length p) (hq : b≤length q)
    (hd : edgeLength p q≤d) :
    DiskCovering.Geometry.Basic.VectorAngle.angle p q≤radialChordAngle a b d := by
  have hd0 : 0≤d := (length_nonneg _).trans hd
  by_cases hlong : |a^2-b^2|≤d^2
  · rw [radialChordAngle,ite_eq_left hlong]
    obtain ⟨hc,hga,hgb⟩ := long_chord_gates ha hb hlong
    apply angle_le_arccos_of_radial_chord ha hb hp hq hc hga hgb
    have hs : 0 ≤ (d-edgeLength p q)*(d+edgeLength p q) :=
      mul_nonneg (sub_nonneg.mpr hd)
      (add_nonneg hd0 (length_nonneg (vsub p q)))
    have hi := chordCosine_identity (d:=d) ha.ne' hb.ne'
    nlinarith only [hs,hi]
  · rw [radialChordAngle,ite_eq_right hlong]
    have hshort : d^2 < |a^2-b^2| := lt_of_not_ge hlong
    rcases le_total a b with hab|hba
    · have hprod := mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hb.le ha.le)
      have hsign : a^2-b^2≤0 := by nlinarith only [hprod]
      rw [abs_of_nonpos hsign] at hshort
      have hdb : d≤b := nonneg_le_of_sq_le hd0 hb.le (by
        nlinarith only [hshort,sq_nonneg a])
      have hqp : edgeLength q p≤b := by
        rw [edgeLength_swap q p]
        exact hd.trans hdb
      have h := angle_le_arcsin_far_endpoint hb hq (ha.trans_le hp) hqp
      rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm q p,edgeLength_swap q p] at h
      rw [max_eq_right hab]
      exact h.trans (Real.arcsin_le_arcsin (div_le_div_of_nonneg_right hd hb.le))
    · have hprod := mul_nonneg (sub_nonneg.mpr hba) (add_nonneg ha.le hb.le)
      have hsign : 0≤a^2-b^2 := by nlinarith only [hprod]
      rw [abs_of_nonneg hsign] at hshort
      have hda : d≤a := nonneg_le_of_sq_le hd0 ha.le (by
        nlinarith only [hshort,sq_nonneg b])
      have h := angle_le_arcsin_far_endpoint ha hp (hb.trans_le hq) (hd.trans hda)
      rw [max_eq_left hba]
      exact h.trans (Real.arcsin_le_arcsin (div_le_div_of_nonneg_right hd ha.le))

theorem radialChordAngle_scale {r a b d : ℝ}
    (hr : 0<r) (ha : 0<a) (hb : 0<b) :
    radialChordAngle (r*a) (r*b) (r*d)=radialChordAngle a b d := by
  have hab : |(r*a)^2-(r*b)^2|=r^2*|a^2-b^2| := by
    rw [show (r*a)^2-(r*b)^2=r^2*(a^2-b^2) by ring,
      abs_mul,abs_of_nonneg (sq_nonneg r)]
  have hgate : (|(r*a)^2-(r*b)^2|≤(r*d)^2) ↔ |a^2-b^2|≤d^2 := by
    rw [hab,mul_pow]
    constructor
    · intro h
      exact le_of_mul_le_mul_left h (sq_pos_of_pos hr)
    · intro h
      exact mul_le_mul_of_nonneg_left h (sq_nonneg r)
  have hcos : chordCosine (r*a) (r*b) (r*d)=chordCosine a b d := by
    unfold chordCosine
    field_simp [hr.ne',ha.ne',hb.ne']
  have hmax : max (r*a) (r*b)=r*max a b := by
    rcases le_total a b with hab|hba
    · rw [max_eq_right hab,max_eq_right (mul_le_mul_of_nonneg_left hab hr.le)]
    · rw [max_eq_left hba,max_eq_left (mul_le_mul_of_nonneg_left hba hr.le)]
  have hratio : (r*d)/max (r*a) (r*b)=d/max a b := by
    rw [hmax]
    have hm : 0<max a b := ha.trans_le (le_max_left _ _)
    field_simp [hr.ne',hm.ne']
  unfold radialChordAngle
  by_cases h : |a^2-b^2|≤d^2
  · rw [ite_eq_left (hgate.mpr h),ite_eq_left h,hcos]
  · rw [ite_eq_right (fun hh=>h (hgate.mp hh)),ite_eq_right h,hratio]

theorem radialChordAngle_symm (a b d : ℝ) :
    radialChordAngle a b d=radialChordAngle b a d := by
  have hcos : chordCosine a b d=chordCosine b a d := by
    unfold chordCosine
    congr 1 <;> ring
  unfold radialChordAngle
  rw [abs_sub_comm (a^2) (b^2),hcos,max_comm a b]

def fullChord (a b u : ℝ) : ℝ :=
  radialChordAngle (X a) (X b) (2*Real.sin (Real.pi*u))/(2*Real.pi)

theorem fullChord_symm (a b u : ℝ) : fullChord a b u=fullChord b a u := by
  unfold fullChord
  rw [radialChordAngle_symm]

/-- Direct transport from the original endpoints and their one chord.
The common root/origin has not been moved separately for either end. -/
theorem viewShare_le_fullChord {p q : Point} {a b u : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U)
    (hp : U*X a≤length p) (hq : U*X b≤length q)
    (hu : Real.sin (Real.pi*u)=edgeLength p q/(2*U)) :
    viewShare p q≤fullChord a b u := by
  have hx : 0<X a := by linarith [(X_bounds ha).1]
  have hy : 0<X b := by linarith [(X_bounds hb).1]
  have hr : 0<U := DiskCovering.N23.Lower.Geometry.EarCurvature.upper_pos
  have hd : edgeLength p q=U*(2*Real.sin (Real.pi*u)) := by
    rw [hu]
    field_simp [hr.ne']
  have h := angle_le_radialChordAngle (mul_pos hr hx) (mul_pos hr hy) hp hq hd.le
  rw [radialChordAngle_scale hr hx hy] at h
  exact div_le_div_of_nonneg_right h (by positivity : 0≤2*Real.pi)

/-- A consumer can keep the old proved bound as well without a new
comparison theorem between the two scalar functions. -/
theorem viewShare_le_min_common_full {p q : Point} {a b u : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U)
    (hp : U*X a≤length p) (hq : U*X b≤length q)
    (hu : Real.sin (Real.pi*u)=edgeLength p q/(2*U)) :
    viewShare p q≤min (commonChord a b u) (fullChord a b u) :=
  le_min (DiskCovering.N23.Lower.Geometry.EarJointGeometry.viewShare_le_commonChord ha hb hp hq hu)
    (viewShare_le_fullChord ha hb hp hq hu)

end
end DiskCovering.N23.Lower.Geometry.EarChordDistance
