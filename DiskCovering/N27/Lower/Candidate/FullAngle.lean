module

public import DiskCovering.N27.Lower.Candidate.Network
public import DiskCovering.Energy.Analytic.AnchoredTaylor
public import DiskCovering.Exact.Interval.GapAngleBox
public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import DiskCovering.Energy.Graph.GramDomination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# The full closed candidate angle domain

This is the continuous soundness layer for the actual 105 pair bounds and
14-dimensional rational matrix.  It keeps one common vector of fifteen
gaps, their exact sum `2*pi`, one common root angle vector, and the exact
zero angular gradient.  None of those equalities is replaced by interval
overlap.  The source-specific root stress and Schur identities must still
be supplied when applying `radius_lower_of_full_angle_support`.
-/
namespace DiskCovering.N27.Candidate.FullAngle

open scoped BigOperators
open Exact

def gapCap : ℚ := 465791 / 1000000
def margin : ℚ := 1 / 100000
def piLo : ℚ := 3141592653589 / 1000000000000
def piHi : ℚ := 314159265359 / 100000000000

theorem pi_bounds : (piLo : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piHi : ℝ) := by
  constructor
  · have h := Real.pi_gt_d20
    norm_num [piLo] at ⊢
    linarith
  · have h := Real.pi_lt_d20
    norm_num [piHi] at ⊢
    linarith

def gapBox : GapAngleBox 15 := ⟨fun _ => 0, fun _ => gapCap⟩

noncomputable section

/-- This is the whole closed angle polytope, not a neighborhood of the root. -/
def FullDomain (g : Fin 15 → ℝ) : Prop :=
  (∀ i, 0 ≤ g i ∧ g i ≤ (gapCap : ℝ)) ∧ ∑ i, g i = 2 * Real.pi

def angles (g : Fin 15 → ℝ) (i : Fin 15) : ℝ :=
  GapAngleBox.segmentSumR g 0 i.val

@[simp] theorem angles_zero (g : Fin 15 → ℝ) : angles g 0 = 0 := by
  change (∑ k : Fin 15, if 0 ≤ k.val ∧ k.val < 0 then g k else 0) = 0
  simp

/-- The variables of every pair are differences of one shared angle vector. -/
theorem angles_sub {g : Fin 15 → ℝ} {i j : Fin 15} (hij : i < j) :
    angles g j - angles g i = GapAngleBox.segmentSumR g i.val j.val := by
  unfold angles GapAngleBox.segmentSumR
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  change (if 0 ≤ k.val ∧ k.val < j.val then g k else 0) -
      (if 0 ≤ k.val ∧ k.val < i.val then g k else 0) =
    (if i.val ≤ k.val ∧ k.val < j.val then g k else 0)
  have h := hij
  change i.val < j.val at h
  by_cases hi : k.val < i.val
  · have hj : k.val < j.val := lt_trans hi h
    have hni : ¬ i.val ≤ k.val := by omega
    simp [hi, hj, hni]
  · by_cases hj : k.val < j.val
    · have hik : i.val ≤ k.val := by omega
      simp [hi, hj, hik]
    · simp [hi, hj]

end

/-- Each rational field is checked arithmetically; its enclosure of the
actual root or conductance is kept as a separate real statement. -/
structure PairBounds where
  left : Fin 15
  right : Fin 15
  alphaLo : ℚ
  alphaHi : ℚ
  kLo : ℚ
  kHi : ℚ
  cosLo : ℚ
  cosHi : ℚ
  sinLo : ℚ
  sinHi : ℚ
  lo : ℚ
  hi : ℚ
  nonnegativeSine : Bool
  coefficient : ℚ
  deriving DecidableEq, Repr

namespace PairBounds

def width (p : PairBounds) : ℚ := max (-p.lo) p.hi

def minorant (p : PairBounds) : ℚ :=
  p.cosLo - max p.cosHi 0 * p.width^2 / 12 -
    if p.nonnegativeSine then p.sinHi * p.hi / 3 else p.sinLo * p.lo / 3

def weightedMinorant (p : PairBounds) : ℚ :=
  if 0 ≤ p.minorant then p.kLo * p.minorant else p.kHi * p.minorant

def segmentBounds (p : PairBounds) : ℚ × ℚ :=
  GapAngleBox.pairSegmentBounds gapBox (2*piLo) (2*piHi) p.left.val p.right.val

def Valid (p : PairBounds) : Prop :=
  p.left < p.right ∧ p.alphaLo ≤ p.alphaHi ∧
  0 ≤ p.kLo ∧ p.kLo ≤ p.kHi ∧
  p.cosLo ≤ p.cosHi ∧ p.sinLo ≤ p.sinHi ∧
  p.lo ≤ 0 ∧ 0 ≤ p.hi ∧
  (if p.nonnegativeSine then 0 ≤ p.sinLo else p.sinHi ≤ 0) ∧
  p.lo ≤ p.segmentBounds.1 - p.alphaHi ∧
  p.segmentBounds.2 - p.alphaLo ≤ p.hi ∧
  p.coefficient ≤ p.weightedMinorant

instance (p : PairBounds) : Decidable p.Valid := by
  unfold Valid
  infer_instance

noncomputable section

def Encloses (p : PairBounds) (k a : ℝ) : Prop :=
  (p.alphaLo : ℝ) ≤ a ∧ a ≤ (p.alphaHi : ℝ) ∧
  (p.kLo : ℝ) ≤ k ∧ k ≤ (p.kHi : ℝ) ∧
  (p.cosLo : ℝ) ≤ Real.cos a ∧ Real.cos a ≤ (p.cosHi : ℝ) ∧
  (p.sinLo : ℝ) ≤ Real.sin a ∧ Real.sin a ≤ (p.sinHi : ℝ)

private theorem cast_max (a b : ℚ) : ((max a b : ℚ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
  · have h' : b ≤ a := (lt_of_not_ge h).le
    rw [max_eq_left h', max_eq_left (by exact_mod_cast h')]

theorem shift_bounds {p : PairBounds} (hp : p.Valid)
    {g : Fin 15 → ℝ} (hg : FullDomain g) {k a : ℝ} (ha : p.Encloses k a) :
    (p.lo : ℝ) ≤ (angles g p.right - angles g p.left) - a ∧
      (angles g p.right - angles g p.left) - a ≤ (p.hi : ℝ) := by
  rcases hp with ⟨hij, _, _, _, _, _, _, _, _, hlo, hhi, _⟩
  have hb : gapBox.Contains g := by
    simpa [GapAngleBox.contains_iff, gapBox] using hg.1
  have hslo : ((2*piLo : ℚ) : ℝ) ≤ ∑ i, g i := by
    rw [hg.2]
    push_cast
    linarith [pi_bounds.1]
  have hshi : (∑ i, g i) ≤ ((2*piHi : ℚ) : ℝ) := by
    rw [hg.2]
    push_cast
    linarith [pi_bounds.2]
  have hs := GapAngleBox.segment_bounds_of_box_sum gapBox (2*piLo) (2*piHi)
    g p.left.val p.right.val hb hslo hshi
  change (p.segmentBounds.1 : ℝ) ≤ _ ∧ _ ≤ (p.segmentBounds.2 : ℝ) at hs
  have hlo' : (p.lo : ℝ) ≤ (p.segmentBounds.1 : ℝ) - (p.alphaHi : ℝ) := by
    exact_mod_cast hlo
  have hhi' : (p.segmentBounds.2 : ℝ) - (p.alphaLo : ℝ) ≤ (p.hi : ℝ) := by
    exact_mod_cast hhi
  rw [angles_sub hij]
  constructor <;> linarith [ha.1, ha.2.1, hs.1, hs.2]

/-- The checked signed coefficient is a valid one-sided Taylor support
coefficient even when it is negative. -/
theorem pair_support {p : PairBounds} (hp : p.Valid) {k a t : ℝ}
    (ha : p.Encloses k a) (htlo : (p.lo : ℝ) ≤ t) (hthi : t ≤ (p.hi : ℝ)) :
    (p.coefficient : ℝ) * t^2 ≤ k * AnchoredTaylor.remainder a t := by
  rcases hp with ⟨_, _, hk0, _, _, _, hlo0, hhi0, hsign, _, _, hcoef⟩
  rcases ha with ⟨_, _, hklo, hkhi, hclo, hchi, hslo, hshi⟩
  have hlo0' : (p.lo : ℝ) ≤ 0 := by exact_mod_cast hlo0
  have hhi0' : (0 : ℝ) ≤ p.hi := by exact_mod_cast hhi0
  have hwidth : |t| ≤ (p.width : ℝ) := by
    rw [width, cast_max]
    push_cast
    exact abs_le.mpr ⟨by linarith [le_max_left (-(p.lo : ℝ)) (p.hi : ℝ)],
      hthi.trans (le_max_right _ _)⟩
  have hminor : (p.minorant : ℝ) * t^2 ≤ AnchoredTaylor.remainder a t := by
    cases hbool : p.nonnegativeSine with
    | false =>
        have hsign' : (p.sinHi : ℝ) ≤ 0 := by
          have : p.sinHi ≤ 0 := by simpa [hbool] using hsign
          exact_mod_cast this
        have h := AnchoredTaylor.pair_lower_nonpos_sine hclo hchi
          (hshi.trans hsign') hslo hwidth htlo hthi hlo0' hhi0'
        simpa [minorant, hbool, cast_max] using h
    | true =>
        have hsign' : (0 : ℝ) ≤ p.sinLo := by
          have : 0 ≤ p.sinLo := by simpa [hbool] using hsign
          exact_mod_cast this
        have h := AnchoredTaylor.pair_lower_nonneg_sine hclo hchi
          (hsign'.trans hslo) hshi hwidth htlo hthi hlo0' hhi0'
        simpa [minorant, hbool, cast_max] using h
  have hk : 0 ≤ k := (by exact_mod_cast hk0 : (0 : ℝ) ≤ p.kLo).trans hklo
  have he := AnchoredTaylor.weighted_pair_lower hk hklo hkhi hminor
  have hcast : (p.weightedMinorant : ℝ) =
      AnchoredTaylor.coefficientLower (p.kLo : ℝ) (p.kHi : ℝ) (p.minorant : ℝ) := by
    unfold weightedMinorant AnchoredTaylor.coefficientLower
    by_cases hm : 0 ≤ p.minorant
    · have hm' : (0 : ℝ) ≤ p.minorant := by exact_mod_cast hm
      simp [hm, hm', Rat.cast_mul]
    · have hm' : ¬ (0 : ℝ) ≤ p.minorant := by exact_mod_cast hm
      simp [hm, hm', Rat.cast_mul]
  have hc : (p.coefficient : ℝ) ≤ (p.weightedMinorant : ℝ) := by exact_mod_cast hcoef
  rw [hcast] at hc
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg t)).trans he

end
end PairBounds

def groundIncidence (p : PairBounds) (i : Fin 14) : ℚ :=
  (if p.right = i.succ then 1 else 0) - (if p.left = i.succ then 1 else 0)

def groundMatrix (b : Fin 105 → PairBounds) (i j : Fin 14) : ℚ :=
  ∑ e, (b e).coefficient * groundIncidence (b e) i * groundIncidence (b e) j

def shiftedMatrix (b : Fin 105 → PairBounds) (i j : Fin 14) : ℚ :=
  groundMatrix b i j - if i = j then margin else 0

def check (b : Fin 105 → PairBounds) (gram : GramDomination.Certificate 14 14) : Bool :=
  decide (∀ e, (b e).Valid) && GramDomination.check (shiftedMatrix b) gram

/-- Independent finite trigonometric certificates.  These reduce the real
enclosure obligations to the alpha and conductance intervals alone. -/
def checkTrig (b : Fin 105 → PairBounds) : Bool :=
  decide (∀ e,
    RationalTrig.checkCosRadian (((b e).alphaLo+(b e).alphaHi)/2)
      ((b e).cosLo+((b e).alphaHi-(b e).alphaLo)/2)
      ((b e).cosHi-((b e).alphaHi-(b e).alphaLo)/2) = true ∧
    RationalTrig.checkSinRadian (((b e).alphaLo+(b e).alphaHi)/2)
      ((b e).sinLo+((b e).alphaHi-(b e).alphaLo)/2)
      ((b e).sinHi-((b e).alphaHi-(b e).alphaLo)/2) = true)

noncomputable section

theorem encloses_of_checkTrig (b : Fin 105 → PairBounds)
    (hc : checkTrig b = true) (e : Fin 105) {k a : ℝ}
    (ha : ((b e).alphaLo : ℝ) ≤ a ∧ a ≤ ((b e).alphaHi : ℝ))
    (hk : ((b e).kLo : ℝ) ≤ k ∧ k ≤ ((b e).kHi : ℝ)) :
    (b e).Encloses k a := by
  unfold checkTrig at hc
  have hs := (of_decide_eq_true hc) e
  let q : ℚ := ((b e).alphaLo+(b e).alphaHi)/2
  let ε : ℚ := ((b e).alphaHi-(b e).alphaLo)/2
  have hdom : q-ε ≤ (b e).alphaLo ∧ (b e).alphaHi ≤ q+ε := by
    dsimp [q, ε]
    constructor <;> linarith
  have hcos := ScalarTrigInterval.cos_contains
    (a := ⟨(b e).alphaLo, (b e).alphaHi⟩)
    (b := ⟨(b e).cosLo, (b e).cosHi⟩)
    q ε ((b e).cosLo+ε) ((b e).cosHi-ε) hs.1 hdom
    (by constructor <;> dsimp <;> linarith) ha
  have hsin := ScalarTrigInterval.sin_contains
    (a := ⟨(b e).alphaLo, (b e).alphaHi⟩)
    (b := ⟨(b e).sinLo, (b e).sinHi⟩)
    q ε ((b e).sinLo+ε) ((b e).sinHi-ε) hs.2 hdom
    (by constructor <;> dsimp <;> linarith) ha
  exact ⟨ha.1, ha.2, hk.1, hk.2, hcos.1, hcos.2, hsin.1, hsin.2⟩

private theorem incidence_action (p : PairBounds) (v : Fin 15 → ℝ) (hzero : v 0 = 0) :
    (∑ i : Fin 14, (groundIncidence p i : ℝ) * v i.succ) = v p.right - v p.left := by
  have hfull : (∑ i : Fin 15,
      ((if p.right = i then (1 : ℝ) else 0) - (if p.left = i then 1 else 0)) * v i) =
      v p.right - v p.left := by
    simp [sub_mul, ite_mul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ] at hfull
  have hcast (i : Fin 14) : (groundIncidence p i : ℝ) =
      (if p.right = i.succ then 1 else 0) - (if p.left = i.succ then 1 else 0) := by
    unfold groundIncidence
    split_ifs <;> norm_num
  simp only [hcast]
  simpa only [hzero, mul_zero, zero_add] using hfull

private theorem diagonal_quad (x : Fin 14 → ℝ) :
    GramDomination.quad (fun i j : Fin 14 => if i = j then (margin : ℝ) else 0) x =
      (margin : ℝ) * ∑ i, (x i)^2 := by
  simp [GramDomination.quad, ite_mul, Finset.mul_sum, pow_two, mul_assoc]

theorem matrix_lower_of_check (b : Fin 105 → PairBounds)
    (gram : GramDomination.Certificate 14 14) (hc : check b gram = true)
    (v : Fin 15 → ℝ) (hzero : v 0 = 0) :
    (1/100000 : ℝ) * ∑ i : Fin 14, (v i.succ)^2 ≤
      ∑ e, ((b e).coefficient : ℝ) * (v (b e).right - v (b e).left)^2 := by
  have hgram : GramDomination.check (shiftedMatrix b) gram = true :=
    (Bool.and_eq_true_iff.mp hc).2
  let x : Fin 14 → ℝ := fun i => v i.succ
  have hp := GramDomination.check_sound (shiftedMatrix b) gram hgram x
  have hshift : (fun i j => (shiftedMatrix b i j : ℝ)) =
      (fun i j => (groundMatrix b i j : ℝ) -
        (if i = j then (margin : ℝ) else 0)) := by
    ext i j
    by_cases h : i = j <;> simp [shiftedMatrix, h]
  rw [hshift, GramDomination.quad_sub, diagonal_quad] at hp
  have hid := GramDomination.quad_gram_identity
    (fun i j => (groundMatrix b i j : ℝ))
    (fun e i => (groundIncidence (b e) i : ℝ))
    (fun e => ((b e).coefficient : ℝ))
    (by intro i j; simp [groundMatrix]) x
  have hterms : (∑ e, ((b e).coefficient : ℝ) *
        (∑ i, (groundIncidence (b e) i : ℝ) * x i)^2) =
      ∑ e, ((b e).coefficient : ℝ) * (v (b e).right - v (b e).left)^2 := by
    apply Finset.sum_congr rfl
    intro e he
    rw [show (∑ i, (groundIncidence (b e) i : ℝ) * x i) =
      v (b e).right - v (b e).left from incidence_action (b e) v hzero]
  rw [hid, hterms] at hp
  simpa [margin, x] using sub_nonneg.mp hp

def pairAngles (b : Fin 105 → PairBounds) (θ : Fin 15 → ℝ) (e : Fin 105) : ℝ :=
  θ (b e).right - θ (b e).left

def angularGradient (b : Fin 105 → PairBounds) (k a : Fin 105 → ℝ) (i : Fin 15) : ℝ :=
  ∑ e, 2*k e*Real.sin (a e) *
    ((if (b e).right = i then 1 else 0) - (if (b e).left = i then 1 else 0))

theorem linear_zero_of_gradient_zero (b : Fin 105 → PairBounds)
    (k a : Fin 105 → ℝ) (hgradient : ∀ i, angularGradient b k a i = 0)
    (v : Fin 15 → ℝ) :
    (∑ e, 2*k e*Real.sin (a e)*(v (b e).right-v (b e).left)) = 0 := by
  have ha (e : Fin 105) :
      (v (b e).right-v (b e).left) =
      ∑ i : Fin 15, ((if (b e).right = i then (1 : ℝ) else 0) -
        (if (b e).left = i then 1 else 0))*v i := by
    simp [sub_mul, ite_mul, Finset.sum_sub_distrib]
  simp_rw [ha, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  change (∑ i, angularGradient b k a i * v i) = 0
  simp [hgradient]

/-- Continuous full-domain quadratic support, after the actual real
conductances, root angles, and exact stationary gradient have been bound.
This theorem handles the closed polytope including zero gaps. -/
theorem full_angle_support (b : Fin 105 → PairBounds)
    (gram : GramDomination.Certificate 14 14) (hc : check b gram = true)
    (k : Fin 105 → ℝ) (θstar : Fin 15 → ℝ)
    (hstar0 : θstar 0 = 0)
    (henclose : ∀ e, (b e).Encloses (k e) (pairAngles b θstar e))
    (hgradient : ∀ i, angularGradient b k (pairAngles b θstar) i = 0)
    (g : Fin 15 → ℝ) (hg : FullDomain g) :
    AnchoredTaylor.pairEnergy k (pairAngles b θstar) +
      (1/100000 : ℝ) * ∑ i : Fin 14, (angles g i.succ - θstar i.succ)^2 ≤
        AnchoredTaylor.pairEnergy k (pairAngles b (angles g)) := by
  have hvalid : ∀ e, (b e).Valid := by
    simpa only [decide_eq_true_eq] using (Bool.and_eq_true_iff.mp hc).1
  let v : Fin 15 → ℝ := fun i => angles g i - θstar i
  let a : Fin 105 → ℝ := pairAngles b θstar
  let t : Fin 105 → ℝ := fun e => v (b e).right - v (b e).left
  have hv0 : v 0 = 0 := by simp [v, hstar0]
  have hquad := matrix_lower_of_check b gram hc v hv0
  have hlinear := linear_zero_of_gradient_zero b k a hgradient v
  have hpair (e : Fin 105) :
      ((b e).coefficient : ℝ)*(t e)^2 ≤ k e*AnchoredTaylor.remainder (a e) (t e) := by
    have hs := PairBounds.shift_bounds (hvalid e) hg (henclose e)
    have ht : t e = (angles g (b e).right - angles g (b e).left) - a e := by
      dsimp [t, v, a, pairAngles]
      ring
    rw [ht]
    exact PairBounds.pair_support (hvalid e) (henclose e) hs.1 hs.2
  have hsum := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hpair e)
  have ha (e : Fin 105) : a e + t e = pairAngles b (angles g) e := by
    dsimp [a, t, v, pairAngles]
    ring
  have henergy : (∑ e, k e * AnchoredTaylor.remainder (a e) (t e)) =
      AnchoredTaylor.pairEnergy k (pairAngles b (angles g)) -
        AnchoredTaylor.pairEnergy k a := by
    have hid (e : Fin 105) : k e * AnchoredTaylor.remainder (a e) (t e) =
        2*k e*(1-Real.cos (a e+t e)) -
          2*k e*(1-Real.cos (a e)) - 2*k e*Real.sin (a e)*t e := by
      unfold AnchoredTaylor.remainder
      ring
    simp_rw [hid, ha]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    change AnchoredTaylor.pairEnergy k (pairAngles b (angles g)) -
      AnchoredTaylor.pairEnergy k a - (∑ e, 2*k e*Real.sin (a e)*t e) = _
    have hz : (∑ e, 2*k e*Real.sin (a e)*t e) = 0 := hlinear
    rw [hz, sub_zero]
  rw [henergy] at hsum
  change (1/100000 : ℝ) * ∑ i : Fin 14, (angles g i.succ - θstar i.succ)^2 ≤
      ∑ e, ((b e).coefficient : ℝ)*(t e)^2 at hquad
  linarith

/-- The last implication to a competing radius.  All rods refer to the
same `p`; `hschur` is the actual response-energy inequality, not a numerical
check flag.  The remaining source binding must establish its hypotheses. -/
theorem radius_lower_of_full_angle_support (b : Fin 105 → PairBounds)
    (gram : GramDomination.Certificate 14 14) (hc : check b gram = true)
    (k : Fin 105 → ℝ) (θstar : Fin 15 → ℝ) (hstar0 : θstar 0 = 0)
    (henclose : ∀ e, (b e).Encloses (k e) (pairAngles b θstar e))
    (hgradient : ∀ i, angularGradient b k (pairAngles b θstar) i = 0)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrootEnergy : AnchoredTaylor.pairEnergy k (pairAngles b θstar) = r^2)
    (p : Realization) (hp : p.Admissible s)
    (w : Rod → ℝ) (hw : ∀ e, 0 ≤ w e) (hnorm : ∑ e, w e = 1)
    (g : Fin 15 → ℝ) (hg : FullDomain g)
    (hschur : AnchoredTaylor.pairEnergy k (pairAngles b (angles g)) ≤ p.energy w) :
    r ≤ s := by
  have hl := full_angle_support b gram hc k θstar hstar0 henclose hgradient g hg
  rw [hrootEnergy] at hl
  have hn : 0 ≤ (1/100000 : ℝ)*∑ i : Fin 14, (angles g i.succ-θstar i.succ)^2 := by
    positivity
  exact Realization.radius_le_of_energy_lower hr hs hp w hw hnorm
    (by linarith)






end
end DiskCovering.N27.Candidate.FullAngle
