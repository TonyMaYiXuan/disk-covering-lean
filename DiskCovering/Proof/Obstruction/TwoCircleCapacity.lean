module

public import DiskCovering.Proof.Obstruction.TwoCircleObstruction
public import DiskCovering.Geometry.Circle.HarmonicCapTree
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
Exact bounds on two test circles. The dyadic subdivision covers every
retained pair of center distances. Short polynomial and square-root
proposals are checked before their bounds enter the proof.
-/

namespace DiskCovering.Proof.Obstruction.TwoCircleCapacity

open DiskCovering.Proof.Obstruction.TwoCircleObstruction Exact.Interval Exact.Interval.IntervalPolynomial Geometry.Circle.HarmonicCapTree
noncomputable section

def ratio (q d : ℚ) : ℚ := (d ^ 2 + q ^ 2 - 1) / (2 * d * q)

private theorem ratio_compare {q u v : ℝ} (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (h : 0 ≤ (v - u) * (u * v - (q ^ 2 - 1))) :
    cosine q u ≤ cosine q v := by
  unfold cosine
  apply (div_le_div_iff₀ (by positivity : 0 < 2*u*q) (by positivity : 0 < 2*v*q)).mpr
  have he : (v^2+q^2-1)*(2*u*q)-(u^2+q^2-1)*(2*v*q) =
      2*q*((v-u)*(u*v-(q^2-1))) := by ring
  nlinarith only [he, mul_nonneg (show 0 ≤ 2*q by positivity) h]

def rootFloor (q : ℚ) : ℚ :=
  (Nat.sqrt ((q * 10^12).floor.toNat) : ℚ) / 10^6

private def cosineLower (q : ℚ) (d : Bounds) : ℚ :=
  if d.hi ^ 2 ≤ q ^ 2 - 1 then ratio q d.hi
  else if q ^ 2 - 1 ≤ d.lo ^ 2 then ratio q d.lo
  else rootFloor (1 - 1 / q ^ 2)

private def checkedCosineLower (q : ℚ) (d : Bounds) : Bool :=
  decide (0 < q ∧ 0 < d.lo ∧ d.lo ≤ d.hi) &&
    if d.hi ^ 2 ≤ q ^ 2 - 1 ∨ q ^ 2 - 1 ≤ d.lo ^ 2 then true
    else
      let k := cosineLower q d
      decide (0 ≤ k ∧ (q*k)^2 ≤ q^2-1)

private theorem cosineLower_sound {q : ℚ} {d : Bounds} {x : ℝ}
    (h : checkedCosineLower q d = true) (hx : Contains d x) :
    (cosineLower q d : ℝ) ≤ cosine q x := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hq, hlo, _⟩ := of_decide_eq_true ha
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hloR : (0 : ℝ) < d.lo := by exact_mod_cast hlo
  have hx0 := hloR.trans_le hx.1
  have hhiR := hx0.trans_le hx.2
  unfold cosineLower
  split_ifs with hhi hlow
  · have hs : (d.hi : ℝ) ^ 2 ≤ (q : ℝ)^2-1 := by exact_mod_cast hhi
    have hp : x * (d.hi : ℝ) ≤ (d.hi : ℝ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hx.2 hhiR.le]
    simpa [ratio, cosine] using ratio_compare hqR hhiR hx0
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.2) (sub_nonpos.mpr (by linarith)))
  · have hs : (q : ℝ)^2-1 ≤ (d.lo : ℝ)^2 := by exact_mod_cast hlow
    have hp : (d.lo : ℝ)^2 ≤ (d.lo : ℝ) * x := by
      nlinarith only [mul_le_mul_of_nonneg_left hx.1 hloR.le]
    simpa [ratio, cosine] using ratio_compare hqR hloR hx0
      (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr (by linarith)))
  · let k := rootFloor (1 - 1 / q ^ 2)
    have hg : 0 ≤ k ∧ (q*k)^2 ≤ q^2-1 := by
      simpa [cosineLower, hhi, hlow, k] using hb
    have hk : ((q : ℝ) * (k : ℝ)) ^ 2 ≤ (q : ℝ)^2 - 1 := by exact_mod_cast hg.2
    unfold cosine
    apply (le_div_iff₀ (by positivity : 0 < 2*x*(q : ℝ))).mpr
    change (k : ℝ) * (2*x*(q : ℝ)) ≤ _
    nlinarith only [hk, sq_nonneg (x - (q : ℝ)*(k : ℝ))]

private def fastCos (x : ℚ) : ℚ :=
  1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320

private def angleSearch (k : ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, _, u => u
  | m+1, l, u =>
    let mid := (l+u)/2
    if fastCos mid ≤ k then angleSearch k m l mid
    else angleSearch k m mid u

private def angleProposal (k : ℚ) : ℚ :=
  if 1 ≤ k then 0 else angleSearch k 10 0 (3/2)

def globalAngleCheck (q a : ℚ) : Bool :=
  let k := rootFloor (1 - 1 / q ^ 2)
  decide (1 < q ∧ 0 ≤ k ∧ (q*k)^2 ≤ q^2-1) && Exact.Interval.InverseTrigUpper.acosCheck k a

theorem globalAngle_sound {q a : ℚ} (h : globalAngleCheck q a = true)
    {d : ℝ} (hd : 0 < d) : halfAngle q d ≤ a := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hq, _, hk⟩ := of_decide_eq_true ha
  apply Exact.Interval.InverseTrigUpper.acos_sound hb
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by linarith)
  have hk' : ((q : ℝ) * (rootFloor (1 - 1 / q^2) : ℚ))^2 ≤ (q : ℝ)^2-1 := by
    exact_mod_cast hk
  unfold cosine
  apply (le_div_iff₀ (by positivity : 0 < 2*d*(q : ℝ))).mpr
  nlinarith only [hk', sq_nonneg (d - (q : ℝ)*(rootFloor (1 - 1 / q^2) : ℚ))]

@[no_expose] def angleCheck (q : ℚ) (d : Bounds) (a : ℚ) : Bool :=
  checkedCosineLower q d && Exact.Interval.InverseTrigUpper.acosCheck (cosineLower q d) a

theorem angle_sound {q a : ℚ} {d : Bounds} {x : ℝ}
    (ha : angleCheck q d a = true) (hx : Contains d x) : halfAngle q x ≤ a := by
  obtain ⟨h, htrig⟩ := Bool.and_eq_true_iff.mp ha
  exact Exact.Interval.InverseTrigUpper.acos_sound htrig (cosineLower_sound h hx)

structure WeightedCap where
  target : ℚ
  centralBound : ℚ
  price : ℚ
  linear : ℚ
  quadratic : ℚ
  limit : ℚ
  deriving DecidableEq

private def halfFootprintBracket (p : WeightedCap) (s w y : Bounds) : Bounds :=
  addBounds (scaleBounds w p.linear)
    (scaleBounds (mulBounds s (subBounds (mulBounds w w) (scaleBounds y (1/2))))
      p.quadratic)

private def bracketBound (p : WeightedCap) (t s : Bounds) : ℚ :=
  let w0 := subBounds t s
  let y1 := pointBounds (p.centralBound^2)
  let w1 := scaleBounds (mulBounds
    (subBounds (subBounds (nonnegativePowBounds t 2) (nonnegativePowBounds s 2)) y1)
    (positiveInverse s)) (1/2)
  let first := addBounds (scaleBounds w0 p.linear)
    (scaleBounds (mulBounds s (mulBounds w0 w0)) (p.quadratic/2))
  max first.hi (halfFootprintBracket p s w1 y1).hi

private def sineInput (s : Bounds) : Bounds := ⟨1 - s.hi^2/4, 1 - s.lo^2/4⟩

private def rootBounds (x : Bounds) : Bounds :=
  ⟨rootFloor x.lo, rootFloor x.hi + 1/10^6⟩

private def emptyBox (p : WeightedCap) (t s : Bounds) : Bool :=
  decide (p.centralBound < t.lo - s.hi ∨ p.centralBound < s.lo - t.hi)

private def weightedLeaf (p : WeightedCap) (t s : Bounds) : Bool :=
  let a := angleProposal (cosineLower p.target t)
  let k := angleProposal (s.lo/2)
  let root := rootBounds (sineInput s)
  let bracket := bracketBound p t s
  let prod := max (root.lo*bracket) (root.hi*bracket)
  decide (0 < p.price ∧ 0 ≤ p.quadratic ∧ 0 < t.lo ∧ 0 < s.lo ∧ s.hi ≤ 2 ∧
    CheckSqrt (sineInput s) root ∧ a+p.price*(k+prod) ≤ p.limit) &&
    angleCheck p.target t a && Exact.Interval.InverseTrigUpper.acosCheck (s.lo/2) k

@[no_expose] def weightedCheck (p : WeightedCap) : ℕ → Bounds → Bounds → Bool
  | 0, t, s => emptyBox p t s || weightedLeaf p t s
  | fuel+1, t, s =>
    emptyBox p t s || weightedLeaf p t s ||
      if s.hi - s.lo ≤ t.hi - t.lo then
        weightedCheck p fuel (leftHalf t) s && weightedCheck p fuel (rightHalf t) s
      else
        weightedCheck p fuel t (leftHalf s) && weightedCheck p fuel t (rightHalf s)

private theorem bracketBound_sound {p : WeightedCap} {u v : Bounds} {t s : ℝ}
    (hu : 0 < u.lo) (hv : 0 < v.lo) (ht : Contains u t) (hs : Contains v s) :
    ∀ y ∈ ({(t-s)^2, (p.centralBound : ℝ)^2} : Finset ℝ),
      let w := (t^2-s^2-y)/(2*s)
      (p.linear : ℝ)*w + (p.quadratic : ℝ)*s*(w^2-y/2) ≤ (bracketBound p u v : ℚ) := by
  classical
  intro y hy
  have hvR : (0 : ℝ) < v.lo := by exact_mod_cast hv
  have hs0 := hvR.trans_le hs.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · have hw := subBounds_contains ht hs
    have hfirst := addBounds_contains (scale_left_sound hw p.linear)
      (scale_left_sound (mulBounds_contains hs (mulBounds_contains hw hw)) (p.quadratic/2))
    have h : (addBounds (scaleBounds (subBounds u v) p.linear)
        (scaleBounds (mulBounds v (mulBounds (subBounds u v) (subBounds u v)))
          (p.quadratic/2))).hi ≤ bracketBound p u v := le_max_left _ _
    have hh := (Rat.cast_le (K := ℝ)).mpr h
    have he : (t^2-s^2-(t-s)^2)/(2*s) = t-s := by field_simp [hs0.ne']; ring
    dsimp
    rw [he]
    have hp := hfirst.2.trans hh
    push_cast at hp
    nlinarith only [hp]
  · have hy := (pointBounds_contains (p.centralBound^2))
    have hyR : Contains (pointBounds (p.centralBound^2)) ((p.centralBound : ℝ)^2) := by
      simpa using hy
    have hn := subBounds_contains (subBounds_contains
      (nonnegativePowBounds_contains hu.le ht 2)
      (nonnegativePowBounds_contains hv.le hs 2)) hyR
    have hi := scaleBounds_contains (mulBounds_contains hn (positiveInverse_sound hv hs)) (1/2)
    have he : (t^2-s^2-(p.centralBound : ℝ)^2)*s⁻¹*((1/2 : ℚ) : ℝ) =
        (t^2-s^2-(p.centralBound : ℝ)^2)/(2*s) := by
      push_cast
      field_simp [hs0.ne']
    rw [he] at hi
    have hw := hi
    have hbr := addBounds_contains (scale_left_sound hw p.linear)
      (scale_left_sound (mulBounds_contains hs
        (subBounds_contains (mulBounds_contains hw hw) (scaleBounds_contains hyR (1/2))))
        p.quadratic)
    have hh : (_ : ℚ) ≤ bracketBound p u v := le_max_right _ _
    have h := hbr.2.trans ((Rat.cast_le (K := ℝ)).mpr hh)
    push_cast at h
    dsimp
    nlinarith only [h]

private theorem weightedLeaf_sound {p : WeightedCap} {u v : Bounds} {t s y : ℝ}
    (h : weightedLeaf p u v = true) (ht : Contains u t) (hs : Contains v s)
    (hy : y ∈ Set.Icc ((t-s)^2) ((p.centralBound : ℝ)^2)) :
    halfAngle p.target t + (p.price : ℝ) *
      Geometry.Circle.HarmonicCircleMass.capMass p.linear p.quadratic t s y ≤ (p.limit : ℝ) := by
  generalize ha : angleProposal (cosineLower p.target u) = a at h
  generalize hk : angleProposal (v.lo/2) = k at h
  generalize hr : rootBounds (sineInput v) = root at h
  simp only [weightedLeaf, ha, hk, hr, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hprice, hquad, hu, hv, h2, hroot, htotal⟩, hangle⟩, hinner⟩ := h
  have hpriceR : (0 : ℝ) < p.price := by exact_mod_cast hprice
  have hquadR : (0 : ℝ) ≤ p.quadratic := by exact_mod_cast hquad
  have hvR : (0 : ℝ) < v.lo := by exact_mod_cast hv
  have hs0 := hvR.trans_le hs.1
  have hvr : Contains (sineInput v) (1-s^2/4) := by
    constructor <;> dsimp [sineInput] <;> push_cast <;> nlinarith [hs.1, hs.2]
  have hsin := Exact.Interval.sqrt hroot hvr
  have hkcap := Exact.Interval.InverseTrigUpper.acos_sound hinner
    (show ((v.lo/2 : ℚ) : ℝ) ≤ s/2 by push_cast; linarith [hs.1])
  let U := max (root.lo * bracketBound p u v) (root.hi * bracketBound p u v)
  have hmul : Real.sqrt (1-s^2/4) * (bracketBound p u v : ℚ) ≤ (U : ℝ) := by
    dsimp [U]
    push_cast
    by_cases hsgn : (0 : ℝ) ≤ (bracketBound p u v : ℚ)
    · exact (mul_le_mul_of_nonneg_right hsin.2 hsgn).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hsin.1 (le_of_not_ge hsgn)).trans
        (le_max_left _ _)
  have hend (z : ℝ) (hz : z ∈ ({(t-s)^2, (p.centralBound : ℝ)^2} : Finset ℝ)) :
      Geometry.Circle.HarmonicCircleMass.capMass p.linear p.quadratic t s z ≤ (k : ℝ) + (U : ℝ) := by
    unfold Geometry.Circle.HarmonicCircleMass.capMass
    have hbr := bracketBound_sound hu hv ht hs z hz
    exact add_le_add hkcap ((mul_le_mul_of_nonneg_left hbr (Real.sqrt_nonneg _)).trans hmul)
  have hcap := Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints hquadR hs0 hy
    (hend _ (by simp)) (hend _ (by simp))
  have hb : (a : ℝ) + (p.price : ℝ)*((k : ℝ)+(U : ℝ)) ≤ (p.limit : ℝ) := by
    exact_mod_cast htotal
  exact (add_le_add (angle_sound hangle ht)
    (mul_le_mul_of_nonneg_left hcap hpriceR.le)).trans hb

theorem weighted_sound {p : WeightedCap} {fuel : ℕ} {u v : Bounds} {t s y : ℝ}
    (h : weightedCheck p fuel u v = true) (ht : Contains u t) (hs : Contains v s)
    (hdist : |t-s| ≤ (p.centralBound : ℝ))
    (hy : y ∈ Set.Icc ((t-s)^2) ((p.centralBound : ℝ)^2)) :
    halfAngle p.target t + (p.price : ℝ) *
      Geometry.Circle.HarmonicCircleMass.capMass p.linear p.quadratic t s y ≤ (p.limit : ℝ) := by
  have hn (u v : Bounds) (ht : Contains u t) (hs : Contains v s) :
      emptyBox p u v ≠ true := by
    intro he
    have hb : p.centralBound < u.lo - v.hi ∨ p.centralBound < v.lo - u.hi :=
      of_decide_eq_true he
    have hd := abs_le.mp hdist
    rcases hb with he | he
    · have hz : (p.centralBound : ℝ) ≥ (u.lo : ℝ) - (v.hi : ℝ) :=
        (sub_le_sub ht.1 hs.2).trans hd.2
      exact (not_lt_of_ge (by exact_mod_cast hz)) he
    · have hz : (p.centralBound : ℝ) ≥ (v.lo : ℝ) - (u.hi : ℝ) := by
        linarith [hd.1, ht.2, hs.1]
      exact (not_lt_of_ge (by exact_mod_cast hz)) he
  induction fuel generalizing u v with
  | zero =>
    rcases Bool.or_eq_true_iff.mp h with he | hl
    · exact (hn u v ht hs he).elim
    · exact weightedLeaf_sound hl ht hs hy
  | succ fuel ih =>
    simp only [weightedCheck, Bool.or_eq_true_iff] at h
    rcases h with (he | hl) | hsplit
    · exact (hn u v ht hs he).elim
    · exact weightedLeaf_sound hl ht hs hy
    · split_ifs at hsplit
      · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hsplit
        rcases midpoint_cases ht with ht | ht
        · exact ih hl ht hs
        · exact ih hr ht hs
      · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hsplit
        rcases midpoint_cases hs with hs | hs
        · exact ih hl ht hs
        · exact ih hr ht hs

def diskAngle (q d : ℝ) : ℝ :=
  if d = 0 then if q ≤ 1 then Real.pi else 0 else halfAngle q d

theorem diskAngle_nonneg (q d : ℝ) : 0 ≤ diskAngle q d := by
  unfold diskAngle
  split_ifs <;> first | exact Real.pi_pos.le | exact le_rfl | exact angle_nonneg _ _

theorem diskAngle_le_pi (q d : ℝ) : diskAngle q d ≤ Real.pi := by
  unfold diskAngle
  split_ifs <;> first | exact Real.pi_pos.le | exact le_rfl | exact Real.arccos_le_pi _

private theorem diskAngle_zero {q d : ℝ} (hq : 1 < q) (hd : 0 ≤ d) (hle : d ≤ q-1) :
    diskAngle q d = 0 := by
  by_cases hz : d = 0
  · simp [diskAngle, hz, not_le.mpr hq]
  have hd' := lt_of_le_of_ne hd (Ne.symm hz)
  rw [diskAngle, ite_eq_right hz, halfAngle, Real.arccos_eq_zero]
  unfold cosine
  apply (le_div_iff₀ (by positivity : 0 < 2*d*q)).mpr
  nlinarith only [mul_nonneg (show 0 ≤ q-d-1 by linarith) (show 0 ≤ q-d+1 by linarith)]

private def cosProposal (x : ℚ) : ℚ :=
  1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 +
    x^12/479001600 - x^14/87178291200 + x^16/20922789888000

private def wideSearch (k : ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, _, u => u
  | m+1, l, u =>
    let mid := (l+u)/2
    if cosProposal mid + 1/10^10 ≤ k then wideSearch k m l mid
    else wideSearch k m mid u

private def wideAngle (k : ℚ) : ℚ :=
  if 1 ≤ k then 0
  else if cosProposal (157/50) + 1/10^10 ≤ k then wideSearch k 15 0 (157/50)
  else 22/7

private def wideAngleCheck (k a : ℚ) : Bool :=
  if 1 ≤ k then decide (0 ≤ a)
  else decide (22/7 ≤ a) ||
    (decide (0 ≤ a ∧ a ≤ 157/50) && Exact.Interval.RationalTrig.checkCosRadian a (-1) k)

private theorem wideAngle_sound {k a : ℚ} (h : wideAngleCheck k a = true)
    {x : ℝ} (hlo : (k : ℝ) ≤ x) : Real.arccos x ≤ (a : ℝ) := by
  unfold wideAngleCheck at h
  split_ifs at h with hk
  · rw [Real.arccos_of_one_le ((show (1 : ℝ) ≤ k by exact_mod_cast hk).trans hlo)]
    exact_mod_cast (of_decide_eq_true h : 0 ≤ a)
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have h' : (22/7 : ℝ) ≤ a := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h : (22/7 : ℚ) ≤ a)
    exact (Real.arccos_le_pi _).trans (Real.pi_lt_d4.le.trans (by linarith))
  · obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ha0, ha1⟩ : 0 ≤ a ∧ a ≤ 157/50 := of_decide_eq_true ha
    have ha0' : (0 : ℝ) ≤ a := by exact_mod_cast ha0
    have ha1' : (a : ℝ) ≤ 157/50 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr ha1
    have hcos := (Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ hc).2
    rw [← Real.arccos_cos ha0' (by linarith [Real.pi_gt_d2])]
    exact Real.antitone_arccos (hcos.trans hlo)

private def diskAngleProposal (q : ℚ) (u : Bounds) : ℚ :=
  if 1 < q ∧ u.hi ≤ q-1 then 0
  else if u.lo ≤ 0 then
    if 1 < q then wideAngle (rootFloor (1 - 1/q^2)) else 22/7
  else wideAngle (cosineLower q u)

private def diskAngleCheck (q : ℚ) (u : Bounds) (a : ℚ) : Bool :=
  if 1 < q ∧ u.hi ≤ q-1 then decide (0 ≤ a)
  else if u.lo ≤ 0 then
    if 1 < q then globalAngleCheck q a else decide (22/7 ≤ a)
  else checkedCosineLower q u && wideAngleCheck (cosineLower q u) a

private theorem diskAngle_sound {q a : ℚ} {u : Bounds} {d : ℝ}
    (h : diskAngleCheck q u a = true) (hd : Contains u d) (hd0 : 0 ≤ d) :
    diskAngle q d ≤ (a : ℝ) := by
  unfold diskAngleCheck at h
  split_ifs at h with hempty hzero hq
  · have hq : (1 : ℝ) < q := by exact_mod_cast hempty.1
    have he : (u.hi : ℝ) ≤ (q : ℝ)-1 := by exact_mod_cast hempty.2
    rw [diskAngle_zero hq hd0 (hd.2.trans he)]
    exact_mod_cast (of_decide_eq_true h : 0 ≤ a)
  · have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    by_cases hz : d = 0
    · have hs := globalAngle_sound h (d := 1) zero_lt_one
      simpa [diskAngle, hz, not_le.mpr hq'] using (angle_nonneg _ _).trans hs
    · simpa only [diskAngle, ite_eq_right hz] using globalAngle_sound h (lt_of_le_of_ne hd0 (Ne.symm hz))
  · have ha : (22/7 : ℝ) ≤ a := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h : (22/7 : ℚ) ≤ a)
    exact (diskAngle_le_pi _ _).trans (Real.pi_lt_d4.le.trans (by linarith))
  · have hlo : (0 : ℝ) < u.lo := by exact_mod_cast (lt_of_not_ge hzero)
    obtain ⟨hc, hwide⟩ := Bool.and_eq_true_iff.mp h
    rw [diskAngle, ite_eq_right (ne_of_gt (hlo.trans_le hd.1))]
    exact wideAngle_sound hwide (cosineLower_sound hc hd)

structure TestCircle where
  radius : ℚ
  weight : ℚ
  deriving DecidableEq

def circlePrice (tests : List TestCircle) : ℚ :=
  (tests.map TestCircle.weight).sum

def circleMass (tests : List TestCircle) (d : ℝ) : ℝ :=
  (tests.map fun c => (c.weight : ℝ) * diskAngle c.radius d).sum

def circleParameters (R : ℚ) (tests : List TestCircle) : Bool :=
  tests.all fun c => decide (0 < c.radius ∧ c.radius ≤ R ∧ 0 ≤ c.weight)

private def circlesLeaf (tests : List TestCircle) (u : Bounds) (limit : ℚ) : Bool :=
  let data := tests.map fun q => (q, diskAngleProposal q.radius u)
  decide ((data.map fun (q, a) => q.weight * a).sum ≤ limit) &&
    data.all fun (q, a) => decide (0 ≤ q.weight) && diskAngleCheck q.radius u a

@[no_expose] def circlesCheck (tests : List TestCircle) (limit : ℚ) : ℕ → Bounds → Bool
  | 0, u => circlesLeaf tests u limit
  | fuel+1, u => circlesLeaf tests u limit ||
    (circlesCheck tests limit fuel (leftHalf u) && circlesCheck tests limit fuel (rightHalf u))

private theorem circlesLeaf_sound {tests : List TestCircle} {u : Bounds} {limit : ℚ}
    (h : circlesLeaf tests u limit = true) {d : ℝ} (hd : Contains u d) (hd0 : 0 ≤ d) :
    circleMass tests d ≤ (limit : ℝ) := by
  obtain ⟨hle, hall⟩ := Bool.and_eq_true_iff.mp h
  let result := fun qs : List TestCircle => (qs.map fun q =>
    q.weight * diskAngleProposal q.radius u).sum
  have hbound : result tests ≤ limit := by
    simpa [result, List.map_map, Function.comp_def] using (of_decide_eq_true hle :
      (((tests.map fun q => (q, diskAngleProposal q.radius u)).map fun (q, a) => q.weight * a).sum ≤ limit))
  have hb (qs : List TestCircle) (hqs : ∀ q ∈ qs, 0 ≤ q.weight ∧
      diskAngleCheck q.radius u (diskAngleProposal q.radius u) = true) :
      circleMass qs d ≤ (result qs : ℝ) := by
    induction qs with
    | nil => simp [circleMass, result]
    | cons q qs ih =>
      obtain ⟨hw, hc⟩ := hqs q (by simp)
      have hq : (0 : ℝ) ≤ q.weight := by exact_mod_cast hw
      have hrest := ih (fun x hx => hqs x (List.mem_cons_of_mem _ hx))
      have hcap := mul_le_mul_of_nonneg_left (diskAngle_sound hc hd hd0) hq
      simp only [circleMass, result, List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul] at *
      exact add_le_add hcap hrest
  apply (hb tests _).trans ((Rat.cast_le (K := ℝ)).mpr hbound)
  intro q hq
  have h := List.all_eq_true.mp hall (q, diskAngleProposal q.radius u)
    (List.mem_map.mpr ⟨q, hq, rfl⟩)
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩

theorem circles_sound {tests : List TestCircle} {u : Bounds} {fuel : ℕ} {limit : ℚ}
    (h : circlesCheck tests limit fuel u = true) {d : ℝ}
    (hd : Contains u d) (hd0 : 0 ≤ d) : circleMass tests d ≤ (limit : ℝ) := by
  induction fuel generalizing u with
  | zero => exact circlesLeaf_sound h hd hd0
  | succ fuel ih =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact circlesLeaf_sound h hd hd0
    · rcases midpoint_cases hd with hd | hd
      · exact ih (Bool.and_eq_true_iff.mp h).1 hd
      · exact ih (Bool.and_eq_true_iff.mp h).2 hd

end
end DiskCovering.Proof.Obstruction.TwoCircleCapacity
