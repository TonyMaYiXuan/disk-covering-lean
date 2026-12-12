module

public import DiskCovering.Geometry.Basic.VectorAngle
public import DiskCovering.Geometry.Basic.Planar
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-!
The finite holonomy and continuity needed to move a winding computation
back to the fixed target origin.  A closed list of actual nonzero rays has
an angular sum in `2*pi*ℤ`: normalized complex directions telescope in the
finite product.  This is independent of polygonal Jordan theory.
-/

namespace DiskCovering.Geometry.Rod.AngularHolonomy
open DiskCovering.Geometry.Basic (blend cross dot length length_sq sqDist_pos sqNorm vadd vsmul vsub)

open Basic.VectorAngle
open scoped BigOperators Topology
noncomputable section

/-- Principal oriented increment, with the zero-cross-product case assigned
zero.
-/
def signedAngle (u v : Point) : ℝ :=
  if 0 < cross u v then angle u v
  else if cross u v < 0 then -angle u v else 0

theorem signedAngle_of_pos {u v : Point} (h : 0 < cross u v) :
    signedAngle u v = angle u v := by simp [signedAngle, h]

theorem signedAngle_of_neg {u v : Point} (h : cross u v < 0) :
    signedAngle u v = -angle u v := by
  simp [signedAngle, h, not_lt_of_ge h.le]

theorem signedAngle_swap (u v : Point) : signedAngle v u = -signedAngle u v := by
  have hs : cross v u = -cross u v := by dsimp [cross]; ring
  rcases lt_trichotomy (cross u v) 0 with hn | hz | hp
  · have hv : 0 < cross v u := by rw [hs]; linarith
    rw [signedAngle_of_pos hv, signedAngle_of_neg hn, neg_neg, angle_symm]
  · simp [signedAngle, hz, hs]
  · have hv : cross v u < 0 := by rw [hs]; linarith
    rw [signedAngle_of_neg hv, signedAngle_of_pos hp, angle_symm]

theorem length_pos_of_ne_origin {u : Point} (hu : u ≠ (0,0)) : 0 < length u := by
  have hs : 0 < sqNorm u := by
    have h := sqDist_pos hu
    simpa [sqDist, sqNorm] using h
  exact Real.sqrt_pos.mpr hs

/-- If a segment avoids the angular origin, collinear endpoint rays point
in the same direction.  Opposite rays would give the explicit convex
combination with weights proportional to their lengths. -/
theorem angle_zero_of_segment_avoids {a b z : Point}
    (havoid : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → blend t a b ≠ z)
    (hcross : cross (vsub a z) (vsub b z) = 0) :
    angle (vsub a z) (vsub b z) = 0 := by
  let u := vsub a z
  let v := vsub b z
  have ha : a ≠ z := by simpa [blend] using havoid 1 (by norm_num) (by norm_num)
  have hb : b ≠ z := by simpa [blend] using havoid 0 (by norm_num) (by norm_num)
  have hu0 : u ≠ (0,0) := by
    intro h
    apply ha
    apply Prod.ext
    · have h' := congrArg Prod.fst h; dsimp [u, vsub] at h'; linarith
    · have h' := congrArg Prod.snd h; dsimp [u, vsub] at h'; linarith
  have hv0 : v ≠ (0,0) := by
    intro h
    apply hb
    apply Prod.ext
    · have h' := congrArg Prod.fst h; dsimp [v, vsub] at h'; linarith
    · have h' := congrArg Prod.snd h; dsimp [v, vsub] at h'; linarith
  have hLu := length_pos_of_ne_origin hu0
  have hLv := length_pos_of_ne_origin hv0
  have hL := mul_pos hLu hLv
  have hgram : (dot u v)^2 = (length u * length v)^2 := by
    have h := Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq u v
    change cross u v = 0 at hcross
    rw [hcross] at h
    norm_num only [zero_pow, zero_add] at h
    rw [← length_sq, ← length_sq] at h
    simpa [mul_pow] using h
  have hdot : dot u v = length u * length v := by
    by_contra hne
    have hneg : dot u v = -(length u * length v) := by
      have hf : (dot u v-length u*length v)*(dot u v+length u*length v)=0 := by
        nlinarith [hgram]
      rcases mul_eq_zero.mp hf with h | h
      · exact False.elim (hne (sub_eq_zero.mp h))
      · linarith
    have hzero : sqNorm (vadd (vsmul (length v) u) (vsmul (length u) v)) = 0 := by
      calc
        _ = length v ^ 2 * sqNorm u + length u ^ 2 * sqNorm v +
            2 * length u * length v * dot u v := by
          dsimp [sqNorm, vadd, vsmul, dot]
          ring
        _ = 0 := by rw [← length_sq, ← length_sq, hneg]; ring
    have hx : length v*u.1+length u*v.1=0 := by
      dsimp [sqNorm, vadd, vsmul] at hzero
      nlinarith [sq_nonneg (length v*u.2+length u*v.2)]
    have hy : length v*u.2+length u*v.2=0 := by
      dsimp [sqNorm, vadd, vsmul] at hzero
      nlinarith [sq_nonneg (length v*u.1+length u*v.1)]
    have hsum : 0 < length u + length v := add_pos hLu hLv
    let t := length v/(length u+length v)
    have ht0 : 0 ≤ t := div_nonneg hLv.le hsum.le
    have ht1 : t ≤ 1 := (div_le_iff₀ hsum).mpr (by linarith)
    apply havoid t ht0 ht1
    apply Prod.ext
    · dsimp [blend, t]
      field_simp [ne_of_gt hsum]
      dsimp [u, v, vsub] at hx ⊢
      nlinarith
    · dsimp [blend, t]
      field_simp [ne_of_gt hsum]
      dsimp [u, v, vsub] at hy ⊢
      nlinarith
  change Real.arccos (dot u v / (length u*length v))=0
  rw [hdot, div_self (ne_of_gt hL), Real.arccos_one]

theorem signedAngle_bounds (u v : Point) :
    -angle u v ≤ signedAngle u v ∧ signedAngle u v ≤ angle u v := by
  have h := (angle_mem_Icc u v).1
  unfold signedAngle
  split_ifs <;> constructor <;> linarith

theorem signedAngle_gram {u v : Point}
    (hzero : cross u v = 0 → angle u v = 0) :
    dot u v = length u * length v * Real.cos (signedAngle u v) ∧
      cross u v = length u * length v * Real.sin (signedAngle u v) := by
  rcases lt_trichotomy (cross u v) 0 with hn | hz | hp
  · rw [signedAngle_of_neg hn, Real.cos_neg, Real.sin_neg]
    exact ⟨gram u v, by simpa only [mul_neg] using cross_eq_of_nonpos hn.le⟩
  · have ha := hzero hz
    simp only [signedAngle, hz, lt_self_iff_false, ite_false]
    constructor
    · simpa only [ha, Real.cos_zero, mul_one] using gram u v
    · simp
  · rw [signedAngle_of_pos hp]
    exact ⟨gram u v, cross_eq_of_nonneg hp.le⟩

def unitComplex (u : Point) : ℂ := ⟨u.1/length u, u.2/length u⟩

theorem unitComplex_ne_zero {u : Point} (hu : 0 < length u) : unitComplex u ≠ 0 := by
  intro h
  have hx : u.1=0 := by
    have he := congrArg Complex.re h
    simpa [unitComplex, ne_of_gt hu] using he
  have hy : u.2=0 := by
    have he := congrArg Complex.im h
    simpa [unitComplex, ne_of_gt hu] using he
  have hs := length_sq u
  dsimp [sqNorm] at hs
  rw [hx, hy] at hs
  nlinarith

/-- The actual increment sends the normalized source vector to the
normalized target vector.  The identities are ordinary dot/cross algebra.
-/
theorem signedAngle_unitComplex {u v : Point}
    (hu : 0 < length u) (hv : 0 < length v)
    (hzero : cross u v = 0 → angle u v = 0) :
    Complex.exp ((signedAngle u v : ℂ)*Complex.I) * unitComplex u = unitComplex v := by
  obtain ⟨hd, hc⟩ := signedAngle_gram hzero
  have hL : length u*length v ≠ 0 := mul_ne_zero (ne_of_gt hu) (ne_of_gt hv)
  have hcos : Real.cos (signedAngle u v) = dot u v/(length u*length v) := by
    apply (eq_div_iff hL).mpr
    nlinarith [hd]
  have hsin : Real.sin (signedAngle u v) = cross u v/(length u*length v) := by
    apply (eq_div_iff hL).mpr
    nlinarith [hc]
  have hsq := length_sq u
  dsimp [sqNorm] at hsq
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, sub_zero, unitComplex]
    rw [hcos, hsin]
    dsimp [dot, cross]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    field_simp [ne_of_gt hu, ne_of_gt hv]
    nlinarith [congrArg (fun q : ℝ => q*v.1) hsq]
  · simp only [Complex.add_im, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, sub_zero, unitComplex]
    rw [hcos, hsin]
    simp only [zero_add]
    field_simp [ne_of_gt hu, ne_of_gt hv]
    dsimp [dot, cross]
    nlinarith [congrArg (fun q : ℝ => q*v.2) hsq]

/-- The complex holonomy of every closed finite vertex list is one.  No
injectivity, planarity, simplicity or winding conclusion is assumed.
-/
theorem angular_holonomy {n : ℕ} (v : Fin n → Point)
    (hv : ∀ i, 0 < length (v i))
    (hzero : ∀ i, cross (v i) (v (finRotate n i))=0 →
      angle (v i) (v (finRotate n i))=0) :
    Complex.exp (((∑ i : Fin n, signedAngle (v i) (v (finRotate n i)) : ℝ) : ℂ) *
      Complex.I) = 1 := by
  classical
  let θ : Fin n → ℝ := fun i => signedAngle (v i) (v (finRotate n i))
  have hedge (i : Fin n) : Complex.exp ((θ i : ℂ)*Complex.I) * unitComplex (v i) =
      unitComplex (v (finRotate n i)) :=
    signedAngle_unitComplex (hv i) (hv (finRotate n i)) (hzero i)
  have hreindex : (∏ i : Fin n, unitComplex (v (finRotate n i))) =
      ∏ i : Fin n, unitComplex (v i) := by
    apply Finset.prod_bij (fun i _ => finRotate n i)
    · intro i _; exact Finset.mem_univ _
    · intro i _ j _ h; exact (finRotate n).injective h
    · intro j _
      refine ⟨(finRotate n).symm j, Finset.mem_univ _, ?_⟩
      exact (finRotate n).apply_symm_apply j
    · intro i _; rfl
  have hprod := congrArg (fun f : Fin n → ℂ => ∏ i, f i) (funext hedge)
  simp only [Finset.prod_mul_distrib] at hprod
  rw [hreindex] at hprod
  have hP : (∏ i : Fin n, unitComplex (v i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => unitComplex_ne_zero (hv i))
  have hprodOne : (∏ i : Fin n, Complex.exp ((θ i : ℂ)*Complex.I))=1 := by
    apply mul_right_cancel₀ hP
    simpa only [one_mul] using hprod
  have hsum : (∑ i : Fin n, (θ i : ℂ)*Complex.I) = ((∑ i, θ i : ℝ) : ℂ)*Complex.I := by
    simp only [← Finset.sum_mul, Complex.ofReal_sum]
  rw [← hsum, Complex.exp_sum]
  exact hprodOne

theorem angular_sum_integer {n : ℕ} (v : Fin n → Point)
    (hv : ∀ i, 0 < length (v i))
    (hzero : ∀ i, cross (v i) (v (finRotate n i))=0 →
      angle (v i) (v (finRotate n i))=0) :
    ∃ k : ℤ, (∑ i : Fin n, signedAngle (v i) (v (finRotate n i))) =
      (k : ℝ)*(2*Real.pi) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (angular_holonomy v hv hzero)
  refine ⟨k, ?_⟩
  have hi := congrArg Complex.im hk
  simpa using hi

theorem two_pi_le_of_positive_angular_sum {n : ℕ} (v : Fin n → Point)
    (hv : ∀ i, 0 < length (v i))
    (hzero : ∀ i, cross (v i) (v (finRotate n i))=0 →
      angle (v i) (v (finRotate n i))=0)
    (hpos : 0 < ∑ i : Fin n, signedAngle (v i) (v (finRotate n i))) :
    2*Real.pi ≤ ∑ i : Fin n, signedAngle (v i) (v (finRotate n i)) := by
  obtain ⟨k, hk⟩ := angular_sum_integer v hv hzero
  have hkR : 0 < (k : ℝ) := by
    by_contra! hkNonpos
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg hkNonpos
      (by positivity : (0 : ℝ) ≤ 2*Real.pi)
    rw [hk] at hpos
    exact not_lt_of_ge hnonpos hpos
  have hkZ : (0 : ℤ) < k := by exact_mod_cast hkR
  have hkOne : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  rw [hk]
  nlinarith [Real.pi_pos]

/-- Continuity also at a same-ray collinearity follows by squeezing the
signed angle between the positive and negative unoriented angle.
-/
theorem continuousAt_signedAngle {X : Type*} [TopologicalSpace X]
    (u v : X → Point) (hu : Continuous u) (hv : Continuous v) (x : X)
    (hu0 : 0 < length (u x)) (hv0 : 0 < length (v x))
    (hzero : cross (u x) (v x)=0 → angle (u x) (v x)=0) :
    ContinuousAt (fun y => signedAngle (u y) (v y)) x := by
  have hc : Continuous (fun y => cross (u y) (v y)) := by fun_prop [cross]
  have ha : ContinuousAt (fun y => angle (u y) (v y)) x := by
    unfold angle
    apply ContinuousAt.arccos
    apply ContinuousAt.div
    · fun_prop [dot]
    · fun_prop [length, sqNorm]
    · exact mul_ne_zero (ne_of_gt hu0) (ne_of_gt hv0)
  rcases lt_trichotomy (cross (u x) (v x)) 0 with hn | hz | hp
  · apply ha.neg.congr_of_eventuallyEq
    have he := (isOpen_lt hc continuous_const).mem_nhds hn
    filter_upwards [he] with y hy
    exact signedAngle_of_neg hy
  · have hazero := hzero hz
    have hsigned : signedAngle (u x) (v x)=0 := by simp [signedAngle, hz]
    change Filter.Tendsto _ (𝓝 x) (𝓝 (signedAngle (u x) (v x)))
    rw [hsigned]
    have ha0 : Filter.Tendsto (fun y => angle (u y) (v y)) (𝓝 x) (𝓝 0) := by
      change Filter.Tendsto (fun y => angle (u y) (v y)) (𝓝 x)
        (𝓝 (angle (u x) (v x))) at ha
      simpa only [hazero] using ha
    have han : Filter.Tendsto (fun y => -angle (u y) (v y)) (𝓝 x) (𝓝 0) := by
      simpa using ha0.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le han ha0
      (fun y => (signedAngle_bounds _ _).1) (fun y => (signedAngle_bounds _ _).2)
  · apply ha.congr_of_eventuallyEq
    have he := (isOpen_lt continuous_const hc).mem_nhds hp
    filter_upwards [he] with y hy
    exact signedAngle_of_pos hy

end
end DiskCovering.Geometry.Rod.AngularHolonomy
