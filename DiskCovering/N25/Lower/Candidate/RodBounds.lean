module

public import DiskCovering.N25.Lower.Candidate.Angles
public import DiskCovering.N25.Lower.Candidate.ExactResponseActual
public import DiskCovering.N25.Lower.Candidate.RodData
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N25.Lower.Candidate.Angles
meta import DiskCovering.N25.Lower.Candidate.ExactResponseActual
meta import DiskCovering.N25.Lower.Candidate.RodData
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-! Whole-domain harmonic rod bounds. Every cosine interval follows from the
same ordered cyclic gaps. There is no local box, copied free vertex, or
unproved numerical maximum in this argument. -/

namespace DiskCovering.N25.Lower.Candidate
open Root (radius)

open scoped BigOperators
open Exact.Interval Upper.QuadraticPair

def endpointRow (k : Anchor) : ℚ × ℚ × ℚ × ℚ := rodEndpointWords[k.val]?.getD (0,0,0,0)

def checkRodEndpoints : Bool :=
  decide (rodEndpointWords.size = 16) &&
  decide (∀ k : Anchor, 0 ≤ lowerTurn k.val ∧ lowerTurn k.val ≤ upperTurn k.val ∧
    upperTurn k.val ≤ 1) &&
  (List.finRange 16).all (fun k =>
    Exact.Interval.RationalTrig.checkCosTurn (lowerTurn k.val) (endpointRow k).1 (endpointRow k).2.1 &&
    Exact.Interval.RationalTrig.checkCosTurn (upperTurn k.val) (endpointRow k).2.2.1 (endpointRow k).2.2.2)

theorem actual_rodEndpoints_check : checkRodEndpoints = true := by native_decide

def separationIndex (i j : Anchor) : Anchor :=
  if h : i.val ≤ j.val then ⟨j.val-i.val, by omega⟩ else ⟨i.val-j.val, by omega⟩

def cosineBounds (k : Anchor) : Bounds :=
  { lo := if lowerTurn k.val ≤ 1/2 ∧ 1/2 ≤ upperTurn k.val then -1
      else min (endpointRow k).1 (endpointRow k).2.2.1
    hi := max (endpointRow k).2.1 (endpointRow k).2.2.2 }

def rodTermBounds (c : ResponseCertificate) (e : Edge) (i j : Anchor) : Bounds :=
  Exact.Certificate.FiniteChecks.mulHull
    (Upper.QuadraticPair.bounds sqrtTwoBounds
      (Upper.QuadraticPair.mul 2 (differenceQ c e i) (differenceQ c e j)))
    (cosineBounds (separationIndex i j))

def rodUpper (c : ResponseCertificate) (e : Edge) : ℚ :=
  ∑ i : Anchor, ∑ j : Anchor, (rodTermBounds c e i j).hi

def checkRodBounds (c : ResponseCertificate) : Bool :=
  decide (∀ e : Edge, rodUpper c e ≤ (9/2)*(Upper.QuadraticPair.bounds sqrtTwoBounds targetQ).lo)

theorem actual_rodBounds_check : checkRodBounds actualResponse = true := by native_decide

noncomputable section

private theorem rat_cast_min (a b : ℚ) : ((min a b : ℚ) : ℝ) = min (a : ℝ) (b : ℝ) := by
  by_cases hab : a ≤ b
  · rw [min_eq_left hab, min_eq_left (by exact_mod_cast hab)]
  · rw [min_eq_right (le_of_not_ge hab), min_eq_right (by exact_mod_cast le_of_not_ge hab)]

private theorem rat_cast_max (a b : ℚ) : ((max a b : ℚ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  by_cases hab : a ≤ b
  · rw [max_eq_right hab, max_eq_right (by exact_mod_cast hab)]
  · rw [max_eq_left (le_of_not_ge hab), max_eq_left (by exact_mod_cast le_of_not_ge hab)]

private theorem cos_increasing_second_half {a b : ℝ}
    (ha : Real.pi ≤ a) (hab : a ≤ b) (hb : b ≤ 2*Real.pi) :
    Real.cos a ≤ Real.cos b := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ 2*Real.pi-b by linarith)
    (show 2*Real.pi-a ≤ Real.pi by linarith)
    (show 2*Real.pi-b ≤ 2*Real.pi-a by linarith)
  simpa only [Real.cos_two_pi_sub] using h

/-- The only interior extremum of cosine on [0,2π] is its minimum at π. -/
private theorem cosine_interval {a b x : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 2*Real.pi) (hax : a ≤ x) (hxb : x ≤ b) :
    (if a ≤ Real.pi ∧ Real.pi ≤ b then -1 else min (Real.cos a) (Real.cos b)) ≤
      Real.cos x ∧ Real.cos x ≤ max (Real.cos a) (Real.cos b) := by
  constructor
  · split_ifs with hcross
    · exact Real.neg_one_le_cos x
    · by_cases hbπ : b ≤ Real.pi
      · exact (min_le_right _ _).trans
          (Real.cos_le_cos_of_nonneg_of_le_pi (ha.trans hax) hbπ hxb)
      · have haπ : Real.pi ≤ a := by
          by_contra hn
          exact hcross ⟨(lt_of_not_ge hn).le, (lt_of_not_ge hbπ).le⟩
        exact (min_le_left _ _).trans (cos_increasing_second_half haπ hax (hxb.trans hb))
  · by_cases hxπ : x ≤ Real.pi
    · exact (Real.cos_le_cos_of_nonneg_of_le_pi ha hxπ hax).trans (le_max_left _ _)
    · exact (cos_increasing_second_half (le_of_not_ge hxπ) hxb hb).trans (le_max_right _ _)

private theorem endpoint_facts (k : Anchor) :
    0 ≤ lowerTurn k.val ∧ lowerTurn k.val ≤ upperTurn k.val ∧ upperTurn k.val ≤ 1 ∧
    Contains ⟨(endpointRow k).1,(endpointRow k).2.1⟩
      (Real.cos (2*Real.pi*(lowerTurn k.val : ℝ))) ∧
    Contains ⟨(endpointRow k).2.2.1,(endpointRow k).2.2.2⟩
      (Real.cos (2*Real.pi*(upperTurn k.val : ℝ))) := by
  have hp := actual_rodEndpoints_check
  unfold checkRodEndpoints at hp
  have h := (Bool.and_eq_true_iff).mp hp
  have hleft := (Bool.and_eq_true_iff).mp h.1
  have hd := of_decide_eq_true hleft.2
  have hk := (List.all_eq_true.mp h.2) k (by simp)
  have hc := (Bool.and_eq_true_iff).mp hk
  exact ⟨(hd k).1,(hd k).2.1,(hd k).2.2,
    Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hc.1,
    Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hc.2⟩

private theorem cosineBounds_contains_ordered {θ : Angle} (hθ : OrderedDomain θ)
    (i j : Anchor) (hij : i.val ≤ j.val) :
    Contains (cosineBounds ⟨j.val-i.val,by omega⟩) (Real.cos (θ j-θ i)) := by
  let k : Anchor := ⟨j.val-i.val,by omega⟩
  obtain ⟨hl0,hlh,hh1,hlo,hhi⟩ := endpoint_facts k
  have hsep := separation_bounds hθ i j hij
  have h0R : (0 : ℝ) ≤ (lowerTurn k.val : ℝ) := by exact_mod_cast hl0
  have h1R : (upperTurn k.val : ℝ) ≤ 1 := by exact_mod_cast hh1
  have hs := cosine_interval
    (show 0 ≤ 2*Real.pi*(lowerTurn k.val : ℝ) by positivity)
    (show 2*Real.pi*(upperTurn k.val : ℝ) ≤ 2*Real.pi by nlinarith [Real.pi_pos])
    hsep.1 hsep.2
  have hcross : (lowerTurn k.val ≤ 1/2 ∧ 1/2 ≤ upperTurn k.val) ↔
      (2*Real.pi*(lowerTurn k.val : ℝ) ≤ Real.pi ∧
        Real.pi ≤ 2*Real.pi*(upperTurn k.val : ℝ)) := by
    constructor
    · intro h
      have hl : (lowerTurn k.val : ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr h.1
      have hh : (1/2 : ℝ) ≤ (upperTurn k.val : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr h.2
      constructor <;> nlinarith [Real.pi_pos]
    · intro h
      have hl : (lowerTurn k.val : ℝ) ≤ 1/2 := by nlinarith [Real.pi_pos]
      have hh : (1/2 : ℝ) ≤ (upperTurn k.val : ℝ) := by nlinarith [Real.pi_pos]
      exact ⟨(Rat.cast_le (K := ℝ)).mp (by simpa using hl),
        (Rat.cast_le (K := ℝ)).mp (by simpa using hh)⟩
  constructor
  · dsimp [cosineBounds]
    split_ifs with hc
    · simpa using Real.neg_one_le_cos (θ j - θ i)
    · have hnc := (not_congr hcross).mp hc
      rw [ite_eq_right hnc] at hs
      rw [rat_cast_min]
      exact (min_le_min hlo.1 hhi.1).trans hs.1
  · dsimp [cosineBounds]
    rw [rat_cast_max]
    exact hs.2.trans (max_le_max hlo.2 hhi.2)

theorem cosineBounds_contains {θ : Angle} (hθ : OrderedDomain θ) (i j : Anchor) :
    Contains (cosineBounds (separationIndex i j)) (Real.cos (θ i-θ j)) := by
  unfold separationIndex
  split_ifs with hij
  · have h := cosineBounds_contains_ordered hθ i j hij
    rw [show θ i-θ j = -(θ j-θ i) by ring, Real.cos_neg]
    exact h
  · exact cosineBounds_contains_ordered hθ j i (by omega)

private theorem rod_bounds_of_check (c : ResponseCertificate) (hc : checkRodBounds c = true) :
    ∀ e : Edge, rodUpper c e ≤ (9/2 : ℚ) * (Upper.QuadraticPair.bounds sqrtTwoBounds targetQ).lo := by
  unfold checkRodBounds at hc
  exact of_decide_eq_true
    (p := ∀ e : Edge, rodUpper c e ≤ (9/2 : ℚ) * (Upper.QuadraticPair.bounds sqrtTwoBounds targetQ).lo) hc

set_option maxHeartbeats 800000 in
theorem harmonic_rod_upper (c : ResponseCertificate) (hc : checkRodBounds c = true)
    (θ : Angle) (hθ : OrderedDomain θ) (e : Edge) :
    sqDist (harmonic c θ (edges e).1) (harmonic c θ (edges e).2) ≤
      (9/2 : ℝ)*radius^2 := by
  have hterm (i j : Anchor) :
      (response c (edges e).1 i-response c (edges e).2 i) *
        (response c (edges e).1 j-response c (edges e).2 j) *
        Real.cos (θ i-θ j) ≤ ((rodTermBounds c e i j).hi : ℝ) := by
    have hprod := Exact.Certificate.FiniteChecks.mulHull_sound
      (Upper.QuadraticPair.real_bounds (Upper.QuadraticPair.mul 2 (differenceQ c e i) (differenceQ c e j)))
      (cosineBounds_contains hθ i j)
    simpa [rodTermBounds, differenceQ, response] using hprod.2
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset Anchor)) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset Anchor)) => hterm i j))
  have hupper : (rodUpper c e : ℝ) ≤
      (9/2 : ℝ)*(Upper.QuadraticPair.bounds sqrtTwoBounds targetQ).lo := by
    simpa [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (rod_bounds_of_check c hc e)
  have ht := (Upper.QuadraticPair.real_bounds targetQ).1
  rw [targetQ_real] at ht
  change sqDist (Energy.Harmonic.HarmonicFourier.realization (response c) θ (edges e).1)
    (Energy.Harmonic.HarmonicFourier.realization (response c) θ (edges e).2) ≤ _
  rw [Energy.Harmonic.HarmonicFourier.rod_quadratic]
  have hsum' : Energy.Harmonic.HarmonicFourier.quadratic
      (Energy.Harmonic.HarmonicFourier.difference edges (response c) e) θ ≤ (rodUpper c e : ℝ) := by
    simpa [Energy.Harmonic.HarmonicFourier.quadratic, Energy.Harmonic.HarmonicFourier.difference,
      rodUpper, Rat.cast_sum] using hsum
  exact hsum'.trans (hupper.trans (mul_le_mul_of_nonneg_left ht (by norm_num)))

theorem actual_harmonic_rod_bound (θ : Angle) (hθ : OrderedDomain θ) (e : Edge) :
    sqDist (harmonic actualResponse θ (edges e).1) (harmonic actualResponse θ (edges e).2) ≤
      (9/2 : ℝ)*radius^2 :=
  harmonic_rod_upper actualResponse actual_rodBounds_check θ hθ e

end
end DiskCovering.N25.Lower.Candidate
