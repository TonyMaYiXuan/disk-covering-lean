module

public import DiskCovering.Geometry.Basic.CoverStability
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section

/-! Principal angle increments on actual short-rod geometry. All statements
are independent of disk count, candidate radius and configuration symmetry. -/

namespace DiskCovering.Geometry.Basic.AngleIncrement

open scoped BigOperators RealInnerProductSpace
open InnerProductGeometry
noncomputable section

def circlePoint (θ : ℝ) : Point := (Real.cos θ, Real.sin θ)
def pointComplex (p : Point) : ℂ := ⟨p.1, p.2⟩
def signedIncrement (x y : Point) : ℝ :=
  Complex.arg (pointComplex y / pointComplex x)
theorem pointComplex_ne_zero {p : Point} (hp : p ≠ (0,0)) :
    pointComplex p ≠ 0 := by
  intro h
  apply hp
  apply Prod.ext
  · have hx := congrArg Complex.re h
    simpa [pointComplex] using hx
  · have hy := congrArg Complex.im h
    simpa [pointComplex] using hy

theorem angle_zero_of_abs_lt_two_pi {x : ℝ}
    (hangle : (x : Real.Angle) = 0) (hsmall : |x| < 2 * Real.pi) : x = 0 := by
  obtain ⟨n, hn⟩ := Real.Angle.coe_eq_zero_iff.mp hangle
  have hn' : (n : ℝ) * (2 * Real.pi) = x := by simpa [zsmul_eq_mul] using hn
  have hpi : 0 < 2 * Real.pi := by positivity
  have hbounds := abs_lt.mp hsmall
  have hupper : (n : ℝ) < 1 := by
    by_contra hnot
    have h := mul_le_mul_of_nonneg_right (le_of_not_gt hnot) hpi.le
    nlinarith [h]
  have hlower : (-1 : ℝ) < n := by
    by_contra hnot
    have h := mul_le_mul_of_nonneg_right (le_of_not_gt hnot) hpi.le
    nlinarith [h]
  have hupperInt : n < 1 := by exact_mod_cast hupper
  have hlowerInt : -1 < n := by exact_mod_cast hlower
  have hn0 : n = 0 := by omega
  rw [hn0] at hn'
  simpa using hn'.symm





private theorem point_ne_zero_of_short_rod {x b : Point} {r : ℝ}
    (hb : r^2 < sqNorm b) (hx : sqDist x b ≤ r^2) : x ≠ (0,0) := by
  intro hzero
  have heq : sqDist (0,0) b = sqNorm b := by dsimp [sqDist, sqNorm]; ring
  rw [hzero, heq] at hx
  linarith

private theorem arg_relative_to_short_rod {x b : Point} {r : ℝ}
    (hb : r^2 < sqNorm b) (hx : sqDist x b ≤ r^2) :
    |Complex.arg (pointComplex x / pointComplex b)| < Real.pi/2 := by
  have hbpos : 0 < sqNorm b := lt_of_le_of_lt (sq_nonneg r) hb
  have hdot : 0 < dot x b := by
    have hid := sqDist_eq x b
    have hxpos := sqNorm_nonneg x
    nlinarith
  have hnorm : Complex.normSq (pointComplex b) = sqNorm b := by
    dsimp [Complex.normSq, pointComplex, sqNorm]
    ring
  have hre : 0 < (pointComplex x / pointComplex b).re := by
    rw [Complex.div_re, ← add_div]
    change 0 < (x.1*b.1 + x.2*b.2) / Complex.normSq (pointComplex b)
    rw [hnorm]
    exact div_pos hdot hbpos
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)

/-- If two points lie in the same closed ball that misses the origin, their
principal signed increment telescopes through its center. -/
theorem signedIncrement_common_disk {x y b : Point} {r : ℝ}
    (hb : r^2 < sqNorm b) (hx : sqDist x b ≤ r^2) (hy : sqDist y b ≤ r^2) :
    signedIncrement x y = Complex.arg (pointComplex y / pointComplex b) -
      Complex.arg (pointComplex x / pointComplex b) := by
  have hxne := pointComplex_ne_zero (point_ne_zero_of_short_rod hb hx)
  have hyne := pointComplex_ne_zero (point_ne_zero_of_short_rod hb hy)
  have hbne : pointComplex b ≠ 0 := by
    apply pointComplex_ne_zero
    intro hzero
    rw [hzero] at hb
    norm_num [sqNorm] at hb
    nlinarith [sq_nonneg r]
  have hxb := arg_relative_to_short_rod hb hx
  have hyb := arg_relative_to_short_rod hb hy
  have hrange : Complex.arg (pointComplex y / pointComplex b) -
      Complex.arg (pointComplex x / pointComplex b) ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hx' := abs_lt.mp hxb
    have hy' := abs_lt.mp hyb
    constructor <;> linarith [Real.pi_pos]
  have hco : (Complex.arg (pointComplex y / pointComplex x) : Real.Angle) =
      ((Complex.arg (pointComplex y / pointComplex b) -
        Complex.arg (pointComplex x / pointComplex b) : ℝ) : Real.Angle) := by
    rw [Complex.arg_div_coe_angle hyne hxne, Real.Angle.coe_sub,
      Complex.arg_div_coe_angle hyne hbne, Complex.arg_div_coe_angle hxne hbne]
    abel
  have he := (Complex.arg_coe_angle_eq_iff_eq_toReal).mp hco
  rw [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hrange] at he
  exact he

/-- Any triangle contained in one such ball has zero signed angle sum. -/
theorem triangle_signedIncrement_zero {x y z b : Point} {r : ℝ}
    (hb : r^2 < sqNorm b) (hx : sqDist x b ≤ r^2)
    (hy : sqDist y b ≤ r^2) (hz : sqDist z b ≤ r^2) :
    signedIncrement x y + signedIncrement y z + signedIncrement z x = 0 := by
  rw [signedIncrement_common_disk hb hx hy,
    signedIncrement_common_disk hb hy hz,
    signedIncrement_common_disk hb hz hx]
  ring

/-- The center of a disk covering a unit-circle point lies farther than its
radius from the origin when twice the radius is below one. -/
theorem boundary_owner_far_from_origin {q b : Point} {r : ℝ}
    (hq : sqNorm q = 1) (hr : 0 ≤ r) (hsmall : 2*r < 1)
    (hqb : length (vsub q b) ≤ r) : r^2 < sqNorm b := by
  have hqnorm : length q = 1 := by
    have hs := length_sq q
    have hn := length_nonneg q
    rw [hq] at hs
    nlinarith
  have htriangle := length_vsub_triangle q b (0,0)
  have hlen : length q ≤ length (vsub q b) + length b := by
    simpa [vsub] using htriangle
  have hb : r < length b := by linarith
  have hsq := length_sq b
  nlinarith [sq_nonneg (length b-r)]

/-- A face witness joined by two radius rods to a unit-circle point is
farther than the radius from the origin when three radii fit below one. -/
theorem boundary_supported_witness_far {q b p : Point} {r : ℝ}
    (hq : sqNorm q = 1) (hr : 0 ≤ r) (hsmall : 3*r < 1)
    (hqb : length (vsub q b) ≤ r) (hpb : length (vsub p b) ≤ r) :
    r^2 < sqNorm p := by
  have hqnorm : length q = 1 := by
    have hs := length_sq q
    have hn := length_nonneg q
    rw [hq] at hs
    nlinarith
  have hfirst := length_vsub_triangle q b (0,0)
  have hsecond := length_vsub_triangle b p (0,0)
  have hfirst' : length q ≤ length (vsub q b) + length b := by simpa [vsub] using hfirst
  have hsecond' : length b ≤ length (vsub p b) + length p := by
    calc
      length b ≤ length (vsub b p) + length p := by simpa [vsub] using hsecond
      _ = length (vsub p b) + length p := by rw [length_vsub_swap]
  have hp : r < length p := by linarith
  have hsq := length_sq p
  nlinarith [sq_nonneg (length p-r)]

private theorem sqDist_symm_owner (p q : Point) : sqDist p q = sqDist q p := by
  dsimp [sqDist]
  ring

private theorem sqDist_le_of_length_owner {p q : Point} {r : ℝ}
    (hr : 0 ≤ r) (h : length (vsub p q) ≤ r) : sqDist p q ≤ r^2 := by
  have hl := length_nonneg (vsub p q)
  have hs : length (vsub p q)^2 = sqDist p q := length_sq (vsub p q)
  nlinarith

/-- Generic finite anchor-to-owner winding transport. The anchor and owner
arrays carry the same cyclic permutation and both rods at every anchor. -/
theorem owner_winding_of_anchor_rods {ι : Type*} [Fintype ι]
    (next : Equiv.Perm ι) (q b : ι → Point) (r : ℝ)
    (hr : 0 ≤ r) (hsmall : 2*r < 1)
    (hunit : ∀ i, sqNorm (q i) = 1)
    (hleft : ∀ i, length (vsub (q i) (b i)) ≤ r)
    (hright : ∀ i, length (vsub (q (next i)) (b i)) ≤ r) :
    (∑ i, signedIncrement (b i) (b (next i))) =
      ∑ i, signedIncrement (q i) (q (next i)) := by
  classical
  have hrr : r^2 < 1 := by nlinarith [sq_nonneg (r-1/2)]
  have hstep (i : ι) :
      signedIncrement (b i) (b (next i)) =
        signedIncrement (q i) (q (next i)) +
          signedIncrement (b i) (q i) - signedIncrement (b (next i)) (q (next i)) := by
    have howner := boundary_owner_far_from_origin (hunit i) hr hsmall (hleft i)
    have hqleft : sqDist (q i) (b i) ≤ r^2 :=
      sqDist_le_of_length_owner hr (hleft i)
    have hqright : sqDist (q (next i)) (b i) ≤ r^2 :=
      sqDist_le_of_length_owner hr (hright i)
    have hbself : sqDist (b i) (b i) ≤ r^2 := by
      simpa [sqDist] using sq_nonneg r
    have htri1 := triangle_signedIncrement_zero howner hbself hqleft hqright
    have hanchor : r^2 < sqNorm (q (next i)) := by rw [hunit]; exact hrr
    have hbisq : sqDist (b i) (q (next i)) ≤ r^2 := by
      rw [sqDist_symm_owner]; exact hqright
    have hbnext : sqDist (b (next i)) (q (next i)) ≤ r^2 := by
      rw [sqDist_symm_owner]
      exact sqDist_le_of_length_owner hr (hleft (next i))
    have hqself : sqDist (q (next i)) (q (next i)) ≤ r^2 := by
      simpa [sqDist] using sq_nonneg r
    have htri2 := triangle_signedIncrement_zero hanchor hbisq hqself hbnext
    have hn1 := signedIncrement_common_disk hanchor hqself hbisq
    have hn2 := signedIncrement_common_disk hanchor hbisq hqself
    have hn3 := signedIncrement_common_disk hanchor hbnext hbisq
    have hn4 := signedIncrement_common_disk hanchor hbisq hbnext
    have hn5 := signedIncrement_common_disk hanchor hqself hbnext
    have hn6 := signedIncrement_common_disk hanchor hbnext hqself
    linarith
  have hperm : (∑ i, signedIncrement (b (next i)) (q (next i))) =
      ∑ i, signedIncrement (b i) (q i) :=
    Equiv.sum_comp next (fun i => signedIncrement (b i) (q i))
  calc
    (∑ i, signedIncrement (b i) (b (next i))) =
      ∑ i, (signedIncrement (q i) (q (next i)) +
        signedIncrement (b i) (q i) - signedIncrement (b (next i)) (q (next i))) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hstep i
    _ = ∑ i, signedIncrement (q i) (q (next i)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hperm]
      ring

theorem pointComplex_circlePoint (u : ℝ) :
    pointComplex (circlePoint u) = Complex.exp ((u : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext
  · simp [pointComplex, circlePoint, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · simp [pointComplex, circlePoint, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
      Complex.sin_ofReal_re]

theorem pointComplex_circlePoint_ratio (u gap : ℝ) :
    pointComplex (circlePoint (u+gap)) / pointComplex (circlePoint u) =
      Complex.cos gap + Complex.sin gap * Complex.I := by
  calc
    _ = Complex.exp ((u+gap : ℝ) * Complex.I - (u : ℂ) * Complex.I) := by
      rw [pointComplex_circlePoint, pointComplex_circlePoint, ← Complex.exp_sub]
    _ = Complex.exp ((gap : ℝ) * Complex.I) := by
      congr 1
      push_cast
      ring
    _ = _ := by simpa using Complex.exp_mul_I (gap : ℂ)

theorem signedIncrement_on_circle_gap {u gap : ℝ}
    (hgap : 0 < gap) (hsmall : gap < Real.pi) :
    signedIncrement (circlePoint u) (circlePoint (u+gap)) = gap := by
  unfold signedIncrement
  rw [pointComplex_circlePoint_ratio]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith⟩


/-- A closed finite cycle has an integral total principal angle. -/
theorem cycle_sum_coe_eq_zero {ι : Type*} [Fintype ι]
    (next : Equiv.Perm ι) (p : ι → Point) (hp : ∀ i, p i ≠ (0, 0)) :
    ((∑ i, signedIncrement (p i) (p (next i)) : ℝ) : Real.Angle) = 0 := by
  have hstep (i : ι) :
      (signedIncrement (p i) (p (next i)) : Real.Angle) =
        (Complex.arg (pointComplex (p (next i))) : Real.Angle) -
          (Complex.arg (pointComplex (p i)) : Real.Angle) := by
    exact Complex.arg_div_coe_angle
      (pointComplex_ne_zero (hp (next i))) (pointComplex_ne_zero (hp i))
  change Real.Angle.coeHom (∑ i, signedIncrement (p i) (p (next i))) = 0
  rw [map_sum]
  simp only [Real.Angle.coe_coeHom]
  simp_rw [hstep]
  rw [Finset.sum_sub_distrib,
    Equiv.sum_comp next (fun i => (Complex.arg (pointComplex (p i)) : Real.Angle))]
  exact sub_self _

/-- A point in a sufficiently small ball around a nonzero vector lies in a
    cone of aperture strictly smaller than π/3 about that vector. -/
theorem angle_lt_pi_div_three_of_close
    (x p : ℂ) (r : ℝ) (hr : 0 ≤ r) (hrmax : r ≤ 5/16)
    (hp : 1 - 2*r ≤ ‖p‖) (hx : ‖x-p‖ ≤ r) :
    angle x p < Real.pi / 3 := by
  have hp0 : 0 < ‖p‖ := by nlinarith
  have hnorm : ‖p‖ ≤ ‖x‖ + ‖x-p‖ := by
    have h := norm_add_le x (p-x)
    have heq : x + (p-x) = p := by ring
    rw [heq, norm_sub_rev] at h
    exact h
  have hx0 : 0 < ‖x‖ := by
    have hn := norm_nonneg x
    nlinarith
  have hsq : ‖x-p‖^2 ≤ r^2 := by
    nlinarith [norm_nonneg (x-p)]
  have hmargin : 4*r^2 < 3*‖p‖^2 := by
    nlinarith [sq_nonneg (‖p‖ - (1-2*r)),
      sq_nonneg (r - 5/16)]
  have hcosId : Real.cos (angle x p) * (‖x‖ * ‖p‖) = ⟪x, p⟫ :=
    cos_angle_mul_norm_mul_norm x p
  have hnormsq := norm_sub_sq_real x p
  have hdotpos : 0 < ⟪x, p⟫ := by
    nlinarith [sq_nonneg (‖x‖ - ‖p‖)]
  have hcospos : 0 < Real.cos (angle x p) := by
    have hp := mul_pos hx0 hp0
    nlinarith
  have hbound : ‖p‖^2 * (1 - (Real.cos (angle x p))^2) ≤ r^2 := by
    nlinarith [sq_nonneg (‖x‖ - Real.cos (angle x p) * ‖p‖)]
  have hcos : (1/2 : ℝ) < Real.cos (angle x p) := by
    by_contra hn
    have hc : Real.cos (angle x p) ≤ 1/2 := le_of_not_gt hn
    have hc2 : (3/4 : ℝ) ≤ 1 - (Real.cos (angle x p))^2 := by
      nlinarith
    have hm := mul_le_mul_of_nonneg_left hc2 (sq_nonneg ‖p‖)
    nlinarith
  by_contra hn
  have hge : Real.pi / 3 ≤ angle x p := le_of_not_gt hn
  have hle := Real.strictAntiOn_cos.antitoneOn
    (show Real.pi / 3 ∈ Set.Icc 0 Real.pi by
      constructor <;> linarith [Real.pi_pos])
    (show angle x p ∈ Set.Icc 0 Real.pi from
      ⟨angle_nonneg x p, angle_le_pi x p⟩) hge
  rw [Real.cos_pi_div_three] at hle
  linarith

/-- General cone estimate; the squared sine comparison is the exact
    certificate needed for a chosen angular threshold. -/
theorem angle_lt_of_close_sine
    (x p : ℂ) (r a : ℝ) (hr : 0 ≤ r) (hp : r < ‖p‖)
    (hx : ‖x-p‖ ≤ r) (ha : 0 ≤ a) (ha2 : a ≤ Real.pi/2)
    (hmargin : r^2 < ‖p‖^2 * (Real.sin a)^2) :
    angle x p < a := by
  have hp0 : 0 < ‖p‖ := lt_of_le_of_lt hr hp
  have hnorm : ‖p‖ ≤ ‖x‖ + ‖x-p‖ := by
    have h := norm_add_le x (p-x)
    have heq : x + (p-x) = p := by ring
    rw [heq, norm_sub_rev] at h
    exact h
  have hx0 : 0 < ‖x‖ := by
    have hn := norm_nonneg x
    linarith
  have hsq : ‖x-p‖^2 ≤ r^2 := by
    nlinarith [norm_nonneg (x-p)]
  have hcosId : Real.cos (angle x p) * (‖x‖ * ‖p‖) = ⟪x, p⟫ :=
    cos_angle_mul_norm_mul_norm x p
  have hnormsq := norm_sub_sq_real x p
  have hdotpos : 0 < ⟪x, p⟫ := by
    nlinarith [sq_nonneg (‖x‖ - ‖p‖)]
  have hcospos : 0 < Real.cos (angle x p) := by
    have hp' := mul_pos hx0 hp0
    nlinarith
  have hbound : ‖p‖^2 * (1 - (Real.cos (angle x p))^2) ≤ r^2 := by
    nlinarith [sq_nonneg (‖x‖ - Real.cos (angle x p) * ‖p‖)]
  have hcos : Real.cos a < Real.cos (angle x p) := by
    by_contra hn
    have hc : Real.cos (angle x p) ≤ Real.cos a := le_of_not_gt hn
    have ha_cos : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], ha2⟩
    have hc2 : (Real.cos (angle x p))^2 ≤ (Real.cos a)^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hc2 (sq_nonneg ‖p‖)
    have htrig := Real.sin_sq_add_cos_sq a
    nlinarith
  by_contra hn
  have hge : a ≤ angle x p := le_of_not_gt hn
  have hle := Real.strictAntiOn_cos.antitoneOn
    (show a ∈ Set.Icc 0 Real.pi by
      constructor
      · exact ha
      · linarith [Real.pi_pos])
    (show angle x p ∈ Set.Icc 0 Real.pi from
      ⟨angle_nonneg x p, angle_le_pi x p⟩) hge
  linarith

theorem pointComplex_sub (p q : Point) :
    pointComplex p - pointComplex q = pointComplex (vsub p q) := by
  apply Complex.ext <;> rfl

theorem pointComplex_norm (p : Point) : ‖pointComplex p‖ = length p := by
  apply (sq_eq_sq₀ (norm_nonneg _) (length_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, length_sq]
  simp [Complex.normSq_apply, pointComplex, sqNorm, pow_two]

theorem pointComplex_circle_norm (θ : ℝ) : ‖pointComplex (circlePoint θ)‖ = 1 := by
  rw [pointComplex_norm]
  unfold length sqNorm circlePoint
  simp [Real.cos_sq_add_sin_sq]

/-- The norm of the sum of two unit-circle endpoints on a short arc. -/
theorem circle_sum_norm (u v : ℝ) (hlo : 0 ≤ v-u) (hhi : v-u ≤ Real.pi) :
    ‖pointComplex (circlePoint u) + pointComplex (circlePoint v)‖ =
      2 * Real.cos ((v-u)/2) := by
  have hsq :
      ‖pointComplex (circlePoint u) + pointComplex (circlePoint v)‖^2 =
        (2 * Real.cos ((v-u)/2))^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      pointComplex, circlePoint]
    have hu := Real.cos_sq_add_sin_sq u
    have hv := Real.cos_sq_add_sin_sq v
    have hc := Real.cos_sub v u
    have hd := Real.cos_two_mul_eq_one_sub ((v-u)/2)
    have he : 2*((v-u)/2) = v-u := by ring
    rw [he] at hd
    have hs := Real.sin_sq_add_cos_sq ((v-u)/2)
    nlinarith
  have hcos : 0 ≤ Real.cos ((v-u)/2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Two radius rods to unit points force a lower bound on the owner's norm.
    The scalar inequality is the exact, sign-safe form of the radial test. -/
theorem owner_norm_of_anchor_sum
    (q₀ q₁ b : ℂ) (r C T : ℝ)
    (hr : 0 ≤ r) (hC : T ≤ C)
    (hq₀ : ‖q₀‖ = 1) (hq₁ : ‖q₁‖ = 1)
    (hrod₀ : ‖q₀-b‖ ≤ r) (hrod₁ : ‖q₁-b‖ ≤ r)
    (hsum : ‖q₀+q₁‖ ≤ 2*C)
    (hstrict : r^2 < 1 + T^2 - 2*C*T) :
    T < ‖b‖ := by
  have hsq₀ : ‖q₀-b‖^2 ≤ r^2 := by nlinarith [norm_nonneg (q₀-b)]
  have hsq₁ : ‖q₁-b‖^2 ≤ r^2 := by nlinarith [norm_nonneg (q₁-b)]
  have he₀ := norm_sub_sq_real q₀ b
  have he₁ := norm_sub_sq_real q₁ b
  have hcauchy := real_inner_le_norm (q₀+q₁) b
  rw [inner_add_left] at hcauchy
  have hmul := mul_le_mul_of_nonneg_right hsum (norm_nonneg b)
  have hquad : 1 + ‖b‖^2 - 2*C*‖b‖ ≤ r^2 := by
    nlinarith
  by_contra hn
  have hbt : ‖b‖ ≤ T := le_of_not_gt hn
  have hprod : 0 ≤ (T-‖b‖) * (2*C-T-‖b‖) :=
    mul_nonneg (sub_nonneg.mpr hbt) (by linarith)
  nlinarith


end
end DiskCovering.Geometry.Basic.AngleIncrement
