module

public import DiskCovering.N22.Lower.Residual.CapacityEndpoint
public import DiskCovering.N22.Lower.Residual.MarkedCalculus

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.LensCalculus

open Energy.Analytic.TriangleCapacity
noncomputable section

/-- The angular distance from the owner ray to the intersection of its
unit disk with the radius-two circle, in radians. -/
def beta (t : ℝ) : ℝ := Real.arccos ((t ^ 2 + 3) / (4 * t))

def body (d a : ℝ) : ℝ := e (ownerDistance a / 2) (d / 2)

def rim (d a : ℝ) : ℝ := (beta (ownerDistance a) + beta d) / Real.pi

def endpointN (a d : ℝ) : ℝ :=
  if 3 ≤ d ^ 2 then capacity .markedDouble a
  else if ownerDistance a ^ 2 + d ^ 2 ≤ 10 then body d a else rim d a

def domain (d : ℝ) : Set ℝ :=
  {a | a ∈ DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDomain U ∧
    11 / 4 ≤ ownerDistance a ∧ ownerDistance a ≤ d + 2}

private theorem radial_eq (a : ℝ) : Energy.SupportCapacity.radialT U a = ownerDistance a := rfl

private theorem body_eq (d : ℝ) : Energy.Analytic.TriangleCapacity.Radial.body U 0 2 (d / 2) = body d := by
  funext a
  simp only [Energy.Analytic.TriangleCapacity.Radial.body, Energy.Analytic.TriangleCapacity.Radial.argument, sub_zero, radial_eq, body]

private theorem hu : 0 < U := by norm_num [U]
private theorem hu' : U ≤ 2 / 7 := by norm_num [U]

/-- The lower threshold on T selects an interval, as T is nondecreasing. -/
theorem convex_domain (d : ℝ) : Convex ℝ (domain d) := by
  intro x hx y hy p q hp hq hpq
  let z := p • x + q • y
  have hm : z ∈ DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDomain U :=
    DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDomain_convex hu hu' hx.1 hy.1 hp hq hpq
  have ht : ownerDistance z ≤ p * ownerDistance x + q * ownerDistance y :=
    (Energy.Analytic.TriangleCapacity.Radial.radial_convexOn hu hu').2 hx.1.1 hy.1.1 hp hq hpq
  refine ⟨hm, ?_, ?_⟩
  · rcases le_total x y with h | h
    · have hxz : x ≤ z := by
        change x ≤ p * x + q * y
        nlinarith [mul_nonneg hq (sub_nonneg.mpr h), congrArg (fun t : ℝ => t * x) hpq]
      exact hx.2.1.trans (Energy.Analytic.TriangleCapacity.Radial.radial_monotoneOn hu hu' hx.1.1 hm.1 hxz)
    · have hyz : y ≤ z := by
        change y ≤ p * x + q * y
        nlinarith [mul_nonneg hp (sub_nonneg.mpr h), congrArg (fun t : ℝ => t * y) hpq]
      exact hy.2.1.trans (Energy.Analytic.TriangleCapacity.Radial.radial_monotoneOn hu hu' hy.1.1 hm.1 hyz)
  · have h := add_le_add (mul_le_mul_of_nonneg_left hx.2.2 hp)
        (mul_le_mul_of_nonneg_left hy.2.2 hq)
    rw [← add_mul, hpq, one_mul] at h
    exact ht.trans h

private theorem physical {d a : ℝ} (hd : 0 < d) (hd3 : d ^ 2 ≤ 3) (ha : a ∈ domain d) :
    Physical (ownerDistance a / 2) (d / 2) := by
  have ht := ha.2.1
  exact ⟨by linarith, by linarith, by nlinarith, by linarith [ha.2.2]⟩

theorem body_concaveOn {d : ℝ} (hd : 0 < d) (hd3 : d ^ 2 ≤ 3) :
    ConcaveOn ℝ (domain d) (body d) := by
  have h := Energy.Analytic.TriangleCapacity.Radial.body_concaveOn (shift := 0) (scale := 2)
    (d := d / 2) hu hu' (by norm_num) (by linarith) (convex_domain d)
    (fun _ ha => ha.1.1) (fun a ha => by
      simpa only [Energy.Analytic.TriangleCapacity.Radial.argument, sub_zero, radial_eq] using physical hd hd3 ha)
  rwa [body_eq] at h

private theorem rim_eq {d a : ℝ} (ha : a ∈ DiskCovering.N22.Lower.Residual.MarkedCalculus.physical U) :
    rim d a = DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDouble U a + (beta d / Real.pi - 1 / 6) := by
  rw [DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDouble_at_U ha]
  unfold rim beta capacity
  ring

theorem rim_concaveOn (d : ℝ) :
    ConcaveOn ℝ (domain d) (rim d) := by
  refine ⟨convex_domain d, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hz := convex_domain d hx hy hp hq hpq
  have h := (DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDouble_concaveOn hu hu').2 hx.1 hy.1 hp hq hpq
  rw [rim_eq hx.1.1, rim_eq hy.1.1, rim_eq hz.1.1]
  simp only [smul_eq_mul] at h ⊢
  nlinarith [congrArg (fun t : ℝ => t * (beta d / Real.pi - 1 / 6)) hpq]

private def discr (t : ℝ) : ℝ := (t ^ 2 - 1) * (9 - t ^ 2)

private theorem beta_trig {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 3) :
    Real.cos (beta t) = (t ^ 2 + 3) / (4 * t) ∧
    Real.sin (beta t) = Real.sqrt (discr t) / (4 * t) := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hden : 0 < 4 * t := by positivity
  have h0 : 0 ≤ (t ^ 2 + 3) / (4 * t) := by positivity
  have h1 : (t ^ 2 + 3) / (4 * t) ≤ 1 := by
    apply (div_le_one hden).mpr
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (sub_nonpos.mpr ht.2)]
  have hdisc : 0 ≤ discr t :=
    mul_nonneg (by nlinarith [ht.1]) (by nlinarith [ht.1, ht.2])
  have hn := Real.sqrt_nonneg (discr t)
  have hsq := Real.sq_sqrt hdisc
  have hid : 1 - ((t ^ 2 + 3) / (4 * t)) ^ 2 =
      (Real.sqrt (discr t) / (4 * t)) ^ 2 := by
    rw [div_pow, div_pow, hsq]
    unfold discr
    field_simp [ht0.ne']
    ring
  constructor
  · exact Real.cos_arccos (by linarith) h1
  · rw [beta, Real.sin_arccos, hid, Real.sqrt_sq (div_nonneg hn hden.le)]

private theorem cosine_difference {t d : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 3)
    (hd : d ∈ Set.Icc (1 : ℝ) 3) :
    Real.cos (beta t + beta d) - cosine (t / 2) (d / 2) =
      ((t ^ 2 - 5) * (d ^ 2 - 5) + 16 -
        Real.sqrt (discr t) * Real.sqrt (discr d)) / (16 * t * d) := by
  rw [Real.cos_add, (beta_trig ht).1, (beta_trig hd).1, (beta_trig ht).2,
    (beta_trig hd).2]
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hd0 : d ≠ 0 := by linarith [hd.1]
  unfold cosine
  field_simp [ht0, hd0]; ring

private theorem sum_mem {t d : ℝ} (ht : 0 < t) (hd : 0 < d) :
    beta t + beta d ∈ Set.Icc (0 : ℝ) Real.pi := by
  have hbound (v : ℝ) (hv : 0 < v) : beta v ≤ Real.pi / 2 := by
    unfold beta
    exact Real.arccos_le_pi_div_two.mpr (by positivity)
  exact ⟨add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _),
    by linarith [hbound t ht, hbound d hd]⟩

theorem value_at_seam {d a : ℝ} (hd : d ∈ Set.Icc (1 : ℝ) 3) (ha : a ∈ domain d)
    (hs : ownerDistance a ^ 2 + d ^ 2 = 10) : rim d a = body d a := by
  let t := ownerDistance a
  have ht : t ∈ Set.Icc (1 : ℝ) 3 := ⟨by linarith [ha.2.1], ha.1.2⟩
  have hsq : d ^ 2 = 10 - t ^ 2 := by linarith
  have hD : discr d = discr t := by unfold discr; rw [hsq]; ring
  have hDt : 0 ≤ discr t := mul_nonneg (by nlinarith [ht.1]) (by nlinarith [ht.1, ht.2])
  have hc := cosine_difference ht hd
  rw [hD, ← pow_two, Real.sq_sqrt hDt] at hc
  have heq : (t ^ 2 - 5) * (d ^ 2 - 5) + 16 - discr t = 0 := by
    rw [hsq]
    dsimp [discr]
    ring
  rw [heq, zero_div, sub_eq_zero] at hc
  have hb := sum_mem (show 0 < t by linarith [ht.1]) (show 0 < d by linarith [hd.1])
  change (beta t + beta d) / Real.pi = Real.arccos (cosine (t / 2) (d / 2)) / Real.pi
  rw [← hc, Real.arccos_cos hb.1 hb.2]

/-- The body ball always bounds the intersection-point expression.  The
discriminant of the comparison is 16(T²+d²−10)², so equality is exact
at tangency. -/
theorem rim_le_body {d a : ℝ} (hd : d ∈ Set.Icc (1 : ℝ) 3) (ha : a ∈ domain d) :
    rim d a ≤ body d a := by
  let t := ownerDistance a
  have ht : t ∈ Set.Icc (1 : ℝ) 3 := ⟨by linarith [ha.2.1], ha.1.2⟩
  have ht0 : 0 < t := by linarith [ht.1]
  have hd0 : 0 < d := by linarith [hd.1]
  have hDt : 0 ≤ discr t := mul_nonneg (by nlinarith [ht.1]) (by nlinarith [ht.1, ht.2])
  have hDd : 0 ≤ discr d := mul_nonneg (by nlinarith [hd.1]) (by nlinarith [hd.1, hd.2])
  let L := (t ^ 2 - 5) * (d ^ 2 - 5) + 16
  have htd : -4 ≤ t ^ 2 - 5 ∧ t ^ 2 - 5 ≤ 4 := ⟨by nlinarith [ht.1],
    by nlinarith [ht.1, ht.2]⟩
  have hdd : -4 ≤ d ^ 2 - 5 ∧ d ^ 2 - 5 ≤ 4 := ⟨by nlinarith [hd.1],
    by nlinarith [hd.1, hd.2]⟩
  have hL : 0 ≤ L := by
    dsimp [L]
    nlinarith [mul_nonneg (sub_nonneg.mpr htd.1) (sub_nonneg.mpr hdd.1),
      mul_nonneg (sub_nonneg.mpr htd.2) (sub_nonneg.mpr hdd.2)]
  have hid : L ^ 2 - discr t * discr d = 16 * (t ^ 2 + d ^ 2 - 10) ^ 2 := by
    dsimp [L, discr]
    ring
  have hroot : (Real.sqrt (discr t) * Real.sqrt (discr d)) ^ 2 = discr t * discr d := by
    rw [mul_pow, Real.sq_sqrt hDt, Real.sq_sqrt hDd]
  have hcomp : Real.sqrt (discr t) * Real.sqrt (discr d) ≤ L := by
    nlinarith [sq_nonneg (t ^ 2 + d ^ 2 - 10),
      mul_nonneg (Real.sqrt_nonneg (discr t)) (Real.sqrt_nonneg (discr d))]
  have hcos : cosine (t / 2) (d / 2) ≤ Real.cos (beta t + beta d) := by
    apply sub_nonneg.mp
    rw [cosine_difference ht hd]
    exact div_nonneg (sub_nonneg.mpr hcomp) (by positivity)
  have hb := sum_mem ht0 hd0
  have hh := Real.arccos_le_arccos hcos
  rw [Real.arccos_cos hb.1 hb.2] at hh
  exact div_le_div_of_nonneg_right hh Real.pi_pos.le

private theorem coefficients {x y z : ℝ} (hxy : x < y) (hxz : x ≤ z) (hzy : z ≤ y) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧ p * x + q * y = z := by
  refine ⟨(y - z) / (y - x), (z - x) / (y - x),
    div_nonneg (sub_nonneg.mpr hzy) (sub_nonneg.mpr hxy.le),
    div_nonneg (sub_nonneg.mpr hxz) (sub_nonneg.mpr hxy.le), ?_, ?_⟩
  · rw [← add_div, show y - z + (z - x) = y - x by ring, div_self (sub_ne_zero.mpr hxy.ne')]
  · field_simp [(sub_pos.mpr hxy).ne']; ring

private theorem between_mem {S : Set ℝ} (hc : Convex ℝ S) {x y z : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxz : x ≤ z) (hzy : z ≤ y) : z ∈ S := by
  rcases lt_or_eq_of_le (hxz.trans hzy) with hxy | hxy
  · obtain ⟨p, q, hp, hq, hpq, hmix⟩ := coefficients hxy hxz hzy
    rw [← hmix]
    exact hc hx hy hp hq hpq
  · rwa [show z = x by linarith]

private theorem above_line {S : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ S f)
    {x y z m b : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hxz : x ≤ z) (hzy : z ≤ y)
    (hleft : m * x + b ≤ f x) (hright : m * y + b ≤ f y) : m * z + b ≤ f z := by
  rcases lt_or_eq_of_le (hxz.trans hzy) with hxy | hxy
  · obtain ⟨p, q, hp, hq, hpq, hmix⟩ := coefficients hxy hxz hzy
    have h := hf.2 hx hy hp hq hpq
    simp only [smul_eq_mul, hmix] at h
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hleft hp)
      (mul_le_mul_of_nonneg_left hright hq)
    calc
      _ = p * (m * x + b) + q * (m * y + b) := by
        calc
          _ = m * (p * x + q * y) + b * (p + q) := by rw [hmix, hpq, mul_one]
          _ = _ := by ring
      _ ≤ _ := hsum.trans h
  · simpa only [show z = x by linarith] using hleft

private theorem radial_sq_mono {d x y : ℝ} (hx : x ∈ domain d) (hy : y ∈ domain d)
    (hxy : x ≤ y) : ownerDistance x ^ 2 ≤ ownerDistance y ^ 2 := by
  have h : ownerDistance x ≤ ownerDistance y :=
    Energy.Analytic.TriangleCapacity.Radial.radial_monotoneOn hu hu' hx.1.1 hy.1.1 hxy
  nlinarith [hx.2.1]

private theorem small_seam_domain {d a : ℝ} (hd : 0 < d) (hd3 : d ^ 2 < 3)
    (ha : a ∈ domain d) (hcut : 10 ≤ ownerDistance a ^ 2 + d ^ 2) :
    d ∈ Set.Icc (1 : ℝ) 3 := by
  have hT := ha.2.1
  have hT3 : ownerDistance a ≤ 3 := ha.1.2
  have hT2 : ownerDistance a ^ 2 ≤ 9 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hT3) (show 0 ≤ 3 + ownerDistance a by linarith)]
  constructor
  · by_contra! h
    have hprod := mul_pos (sub_pos.mpr h) (show 0 < 1+d by linarith)
    nlinarith
  · nlinarith

private theorem small_le_body {d a : ℝ} (hd : 0 < d) (hd3 : d ^ 2 < 3)
    (ha : a ∈ domain d) : endpointN a d ≤ body d a := by
  rw [endpointN, ite_eq_right (not_le.mpr hd3)]
  split_ifs with h
  · exact le_rfl
  · apply rim_le_body _ ha
    exact small_seam_domain hd hd3 ha (le_of_not_ge h)

private theorem small_above_line {d x y z m b : ℝ} (hd : 0 < d) (hd3 : d ^ 2 < 3)
    (hx : x ∈ domain d) (hy : y ∈ domain d) (hxz : x ≤ z) (hzy : z ≤ y)
    (hl : m * x + b ≤ endpointN x d) (hr : m * y + b ≤ endpointN y d) :
    m * z + b ≤ endpointN z d := by
  have hz := between_mem (convex_domain d) hx hy hxz hzy
  have lo := hl.trans (small_le_body hd hd3 hx)
  have hi := hr.trans (small_le_body hd hd3 hy)
  have hbody := body_concaveOn hd hd3.le
  rw [endpointN, ite_eq_right (not_le.mpr hd3)]
  split_ifs with hcut
  · exact above_line hbody hx hy hxz hzy lo hi
  · have hzyR := radial_sq_mono hz hy hzy
    have hycut : ¬ownerDistance y ^ 2 + d ^ 2 ≤ 10 := by linarith
    rw [endpointN, ite_eq_right (not_le.mpr hd3), ite_eq_right hycut] at hr
    by_cases hxcut : ownerDistance x ^ 2 + d ^ 2 ≤ 10
    · have hc : Continuous (fun t => ownerDistance t ^ 2 + d ^ 2) :=
        ((DiskCovering.N22.Lower.Residual.RadialCalculus.continuous_radial U).pow 2).add continuous_const
      obtain ⟨s, hs, hval⟩ := intermediate_value_Icc hxz hc.continuousOn
        (show (10 : ℝ) ∈ Set.Icc (ownerDistance x ^ 2 + d ^ 2)
          (ownerDistance z ^ 2 + d ^ 2) from ⟨hxcut, le_of_not_ge hcut⟩)
      have hs' := between_mem (convex_domain d) hx hz hs.1 hs.2
      have hseam := value_at_seam (a := s) (d := d)
        (small_seam_domain hd hd3 hs' hval.ge) hs' hval
      have hsline := above_line hbody hx hy hs.1 (hs.2.trans hzy) lo hi
      rw [← hseam] at hsline
      exact above_line (rim_concaveOn d) hs' hy hs.2 hzy hsline hr
    · rw [endpointN, ite_eq_right (not_le.mpr hd3), ite_eq_right hxcut] at hl
      exact above_line (rim_concaveOn d) hx hy hxz hzy hl hr

/-- Full closed-domain concavity for the three-branch marked-endpoint N.
At the crossing, the right branch meets the concave extension of the
left branch from below, so interpolation glues the two closed domains. -/
theorem concaveOn (d : ℝ) (hd : 0 < d) :
    ConcaveOn ℝ (domain d) (fun a => endpointN a d) := by
  refine ⟨convex_domain d, ?_⟩
  intro x hx y hy p q hp hq hpq
  let z := p * x + q * y
  have hz : z ∈ domain d := convex_domain d hx hy hp hq hpq
  change p * endpointN x d + q * endpointN y d ≤ endpointN z d
  by_cases hsat : 3 ≤ d ^ 2
  · simp only [endpointN, ite_eq_left hsat]
    rw [← DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDouble_at_U hx.1.1, ← DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDouble_at_U hy.1.1,
      ← DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDouble_at_U hz.1.1]
    exact (DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDouble_concaveOn hu hu').2 hx.1 hy.1 hp hq hpq
  have hsmall := lt_of_not_ge hsat
  by_cases heq : x = y
  · subst y
    dsimp [z]
    simp only [← add_mul, hpq, one_mul, le_refl]
  let m := (endpointN y d - endpointN x d) / (y - x)
  let b := endpointN x d - m * x
  have hl : m * x + b = endpointN x d := by dsimp [b]; ring
  have hr : m * y + b = endpointN y d := by
    dsimp only [b, m]
    field_simp [sub_ne_zero.mpr (Ne.symm heq)]; ring
  have hvalue : p * endpointN x d + q * endpointN y d = m * z + b := by
    rw [← hl, ← hr]
    calc
      _ = m * z + (p + q) * b := by dsimp only [z]; ring
      _ = _ := by rw [hpq, one_mul]
  rw [hvalue]
  have hzx : z - x = q * (y - x) := by
    dsimp [z]
    nlinarith [congrArg (fun t : ℝ => t * x) hpq]
  have hyz : y - z = p * (y - x) := by
    dsimp [z]
    nlinarith [congrArg (fun t : ℝ => t * y) hpq]
  rcases le_total x y with h | h
  · exact small_above_line hd hsmall hx hy
      (sub_nonneg.mp (hzx.symm ▸ mul_nonneg hq (sub_nonneg.mpr h)))
      (sub_nonneg.mp (hyz.symm ▸ mul_nonneg hp (sub_nonneg.mpr h))) hl.le hr.le
  · exact small_above_line hd hsmall hy hx
      (sub_nonpos.mp (hyz.symm ▸ mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr h)))
      (sub_nonpos.mp (hzx.symm ▸ mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr h))) hr.le hl.le

/-- At the ball/intersection contact either expression gives the same
support.  The body derivative can be used there without differentiating a
piecewise expression at the contact. -/
def first (a d : ℝ) : ℝ :=
  if 3 ≤ d ^ 2 then DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDoubleFirst U a
  else if ownerDistance a ^ 2 + d ^ 2 ≤ 10 then
    eFirst (ownerDistance a / 2) (d / 2) * (Energy.SupportCapacity.radialFirst U a / 2)
  else DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDoubleFirst U a

theorem le_tangent {d a x : ℝ} (hd : 0 < d) (ha : a ∈ domain d)
    (hx : x ∈ domain d) (hint : a ∈ interior (DiskCovering.N22.Lower.Residual.MarkedCalculus.physical U))
    (hT : ownerDistance a < 3) (hstrict : ownerDistance a < d + 2) :
    endpointN x d ≤ endpointN a d + first a d * (x - a) := by
  have hder := DiskCovering.N22.Lower.Residual.MarkedCalculus.hasDerivAt_markedDouble hu hu' hint hT
  by_cases hthree : 3 ≤ d ^ 2
  · simp only [endpointN, first, ite_eq_left hthree]
    rw [← DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDouble_at_U hx.1.1, ← DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDouble_at_U ha.1.1]
    exact Energy.Analytic.ConcaveSupportCertificate.le_tangent (DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDouble_concaveOn hu hu')
      ha.1 hx.1 hder
  have hd3 := lt_of_not_ge hthree
  by_cases hcut : ownerDistance a ^ 2 + d ^ 2 ≤ 10
  · have h := Energy.Analytic.TriangleCapacity.Radial.hasDerivAt_body (shift := 0) (scale := 2)
        (d := d / 2) hu hu' hint (by
          simpa only [Energy.Analytic.TriangleCapacity.Radial.argument, sub_zero, radial_eq] using physical hd hd3.le ha)
        (by simp only [Energy.Analytic.TriangleCapacity.Radial.argument, sub_zero, radial_eq]; linarith)
    have hb : HasDerivAt (body d)
        (eFirst (ownerDistance a / 2) (d / 2) * (Energy.SupportCapacity.radialFirst U a / 2)) a := by
      simpa only [body_eq, Energy.Analytic.TriangleCapacity.Radial.bodyFirst,
        Energy.Analytic.TriangleCapacity.Radial.argument, sub_zero, radial_eq] using h
    conv_rhs => simp only [endpointN, first, ite_eq_right hthree, ite_eq_left hcut]
    exact (small_le_body hd hd3 hx).trans
      (Energy.Analytic.ConcaveSupportCertificate.le_tangent (body_concaveOn hd hd3.le) ha hx hb)
  · have hc : Continuous (fun t => ownerDistance t ^ 2 + d ^ 2) :=
        ((DiskCovering.N22.Lower.Residual.RadialCalculus.continuous_radial U).pow 2).add continuous_const
    have hneigh := (isOpen_lt continuous_const hc).mem_nhds (lt_of_not_ge hcut)
    have hlocal : HasDerivAt (fun t => endpointN t d) (DiskCovering.N22.Lower.Residual.MarkedCalculus.markedDoubleFirst U a) a := by
      apply (hder.add_const (beta d / Real.pi - 1 / 6)).congr_of_eventuallyEq
      filter_upwards [hneigh, isOpen_interior.mem_nhds hint] with t ht hti
      rw [endpointN, ite_eq_right hthree, ite_eq_right (not_le.mpr ht)]
      exact rim_eq (interior_subset hti)
    rw [first, ite_eq_right hthree, ite_eq_right hcut]
    exact Energy.Analytic.ConcaveSupportCertificate.le_tangent (concaveOn d hd) ha hx hlocal

set_option maxHeartbeats 600000 in
/-- A single disk centered at a convex multiple of the owner contains
the common witness lens. Its unit enlargement has the exact middle-branch
endpoint angle even when the actual owner radius exceeds t. -/
theorem rim_disk {t d : ℝ} (ht : t ∈ Set.Icc (11/4 : ℝ) 3) (hd : 0 < d)
    (hsmall : d ^ 2 < 3) (hcut : 10 < t ^ 2 + d ^ 2) :
    ∃ v s : ℝ, 0 < v ∧ v ≤ 1 ∧ 0 ≤ s ∧
      (1 - v) * 4 + v - v * (1 - v) * t ^ 2 = s ^ 2 ∧
      d ^ 2 ≤ (v * t) ^ 2 - (1 + s) ^ 2 ∧
      Real.cos (beta t + beta d) = ((v * t) ^ 2 + d ^ 2 - (1 + s) ^ 2) / (2 * (v * t) * d) := by
  have ht0 : 0 < t := by linarith [ht.1]
  have ht' : t ∈ Set.Icc (1 : ℝ) 3 := ⟨by linarith [ht.1], ht.2⟩
  have hd1 : 1 < d := by nlinarith [ht.1, ht.2]
  have hd' : d ∈ Set.Icc (1 : ℝ) 3 := ⟨hd1.le, by nlinarith⟩
  let k := (t ^ 2 - 5) / 4
  let m := (5 - d ^ 2) / 4
  let l := Real.sqrt (discr t) / 4
  let n := Real.sqrt (discr d) / 4
  have hl0 : 0 ≤ l := by dsimp [l]; positivity
  have hn0 : 0 < n := by
    dsimp [n, discr]
    apply div_pos (Real.sqrt_pos.mpr ?_) (by norm_num)
    exact mul_pos (by nlinarith) (by linarith)
  have hk : k ^ 2 + l ^ 2 = 1 := by
    have hDt : 0 ≤ discr t := mul_nonneg (by nlinarith [ht.1]) (by nlinarith [ht.1, ht.2])
    dsimp only [l, k]
    rw [div_pow, div_pow, Real.sq_sqrt hDt]
    dsimp [discr]
    ring
  have hm : m ^ 2 + n ^ 2 = 1 := by
    have hDd : 0 ≤ discr d := mul_nonneg (by nlinarith) (by linarith)
    dsimp only [n, m]
    rw [div_pow, div_pow, Real.sq_sqrt hDd]
    dsimp [discr]
    ring
  have hmk : m ≤ k := by dsimp [m, k]; linarith
  have hm0 : 1 / 2 ≤ m := by dsimp [m]; linarith
  have hlN : l ≤ n := by nlinarith
  have hbase : m * l ≤ k * n :=
    mul_le_mul hmk hlN hl0 (by linarith)
  let den := (2 + k) * n - m * l
  have hden : 2 * n ≤ den := by dsimp [den]; linarith
  have hden0 : 0 < den := by linarith
  let v := 2 * n / den
  let s := v * l / n
  have hv : 0 < v := div_pos (by positivity) hden0
  have hv1 : v ≤ 1 := (div_le_one hden0).mpr hden
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hv.le hl0) hn0.le
  have hdenV : v * den = 2 * n := by dsimp only [v]; field_simp [hden0.ne']
  have hsN : s * n = v * l := by dsimp only [s]; field_simp [hn0.ne']
  have hx : v * (2 + k) = 2 + s * m := by
    have he : (v * (2 + k) - (2 + s * m)) * n = 0 := by
      dsimp only [den] at hdenV
      linear_combination hdenV - m * hsN
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn0.ne')
  have htLen : t ^ 2 = (2 + k) ^ 2 + l ^ 2 := by dsimp only [k] at hk ⊢; nlinarith
  have hP : (v * t) ^ 2 = 4 + 4 * s * m + s ^ 2 := by
    calc
      _ = (v * (2 + k)) ^ 2 + (v * l) ^ 2 := by rw [mul_pow, htLen]; ring
      _ = (2 + s * m) ^ 2 + (s * n) ^ 2 := by rw [hx, hsN]
      _ = _ := by nlinarith [congrArg (fun a : ℝ => s ^ 2 * a) hm]
  have hkT : 4 * (2 + k) = t ^ 2 + 3 := by dsimp [k]; ring
  have hmD : d ^ 2 = 5 - 4 * m := by dsimp [m]; ring
  have htV : v * (t ^ 2 + 3) = 8 + 4 * (s * m) := by rw [← hkT]; nlinarith [hx]
  refine ⟨v, s, hv, hv1, hs, ?_, ?_, ?_⟩
  · nlinarith only [hP, htV]
  · nlinarith only [hP, hsmall, mul_nonneg (show 0 ≤ 4 * m - 2 by linarith) hs]
  · have hdot : v * ((2 + k) * (2 - m) - l * n) = 4 - 2 * m + 2 * s * m - s := by
      calc
        _ = (v * (2 + k)) * (2 - m) - (v * l) * n := by ring
        _ = (2 + s * m) * (2 - m) - s * n ^ 2 := by rw [hx, ← hsN]; ring
        _ = _ := by nlinarith [congrArg (fun a : ℝ => s * a) hm]
    have hct : Real.cos (beta t) = (2 + k) / t := by
      rw [(beta_trig ht').1]
      dsimp only [k]
      field_simp [ht0.ne']
      ring
    have hst : Real.sin (beta t) = l / t := by
      rw [(beta_trig ht').2]
      dsimp only [l]
      field_simp [ht0.ne']
    have hcd : Real.cos (beta d) = (2 - m) / d := by
      rw [(beta_trig hd').1]
      dsimp only [m]
      field_simp [hd.ne']
      ring
    have hsd : Real.sin (beta d) = n / d := by
      rw [(beta_trig hd').2]
      dsimp only [n]
      field_simp [hd.ne']
    rw [Real.cos_add, hct, hst, hcd, hsd]
    calc
      _ = ((2 + k) * (2 - m) - l * n) / (t * d) := by
        field_simp [ht0.ne', hd.ne']

      _ = _ := by
        have hnume : 2 * (v * ((2 + k) * (2 - m) - l * n)) =
            (v * t) ^ 2 + d ^ 2 - (1 + s) ^ 2 := by nlinarith
        rw [← hnume]
        field_simp [hv.ne', ht0.ne', hd.ne']


end

end DiskCovering.N22.Lower.Residual.LensCalculus
