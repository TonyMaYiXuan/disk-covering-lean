module

public import DiskCovering.N21.Lower.Classification.ScalarPointCertificate
public import DiskCovering.N21.Lower.Classification.RadialEndpoint

@[expose] public section

/-!
A complete rational rectangle certificate for the B14 actual-ear endpoint
resource. It bounds physical angles by the Gram inequality. Only rational
rectangles and trigonometric values at specified rational arguments enter
the checker; no concavity of an unproved E function is assumed.
-/

namespace DiskCovering.N21.Lower.Classification.B14EarGrid
open Geometry.Basic (length)

open Exact.Interval DiskCovering.N21.Lower.Classification.Capacity
open Capacity.ScalarPointCertificate

def A : ℚ := 8467/100000
def alpha : ℚ := 157/200
def price : ℚ := 3891/5000
def transfer : ℚ := 2693/10000
def cF : ℚ := 52568015499/250000000000
def cB : ℚ := 159691859201/1000000000000
/-- A slightly relaxed endpoint intercept leaves a strict final margin. -/
def cA : ℚ := 49/200

def arcLo (i : Fin 64) : ℚ := A * (i.val : ℚ) / 64
def arcHi (i : Fin 64) : ℚ := A * ((i.val : ℚ)+1) / 64
def radialLo (j : Fin 64) : ℚ := 1 + (j.val : ℚ)/32
def radialHi (j : Fin 64) : ℚ := 1 + ((j.val : ℚ)+1)/32

structure ArcRow where
  sineLo : Bounds
  cosineHi : Bounds
  rootUpper : ℚ
  radial : ℚ

structure AngleRow where
  value : ℚ
  sine : Bounds
  cosine : Bounds

structure LRow where
  value : ℚ
  sine : Bounds

def checkArc (i : Fin 64) (c : ArcRow) : Bool :=
  Exact.Interval.RationalTrig.checkSinTurn (arcLo i / 2) c.sineLo.lo c.sineLo.hi &&
  Exact.Interval.RationalTrig.checkCosTurn (arcHi i / 2) c.cosineHi.lo c.cosineHi.hi &&
  decide (0 ≤ arcLo i ∧ arcLo i ≤ arcHi i ∧ arcHi i ≤ 1/2 ∧
    0 ≤ c.rootUpper ∧ rationalU^2 - (max 0 c.sineLo.lo)^2 ≤ c.rootUpper^2 ∧
    1 < c.radial ∧ rationalU * (c.radial+1) ≤ c.cosineHi.lo-c.rootUpper)

def checkAngle (c : AngleRow) : Bool :=
  Exact.Interval.RationalTrig.checkSinTurn (c.value/2) c.sine.lo c.sine.hi &&
  Exact.Interval.RationalTrig.checkCosTurn (c.value/2) c.cosine.lo c.cosine.hi &&
  decide (0 ≤ c.value ∧ c.value ≤ 1/2)

def checkL (d : ℚ) (c : LRow) : Bool :=
  decide (1 ≤ d ∧ 0 ≤ c.value ∧ c.value ≤ 1/2) &&
  (decide (c.value = 1/2) ||
    (Exact.Interval.RationalTrig.checkSinTurn (c.value/2) c.sine.lo c.sine.hi &&
      decide (1 ≤ d * c.sine.lo)))

def checkCell (i j : Fin 64) (a : ArcRow) (e : AngleRow) (l : LRow) : Bool :=
  decide
    ((1 ≤ a.radial^2 * (max 0 e.sine.lo)^2 ∨
      (radialHi j ≤ a.radial * e.cosine.lo ∧
        1 ≤ a.radial^2 + (radialHi j)^2 -
          2*a.radial*radialHi j*e.cosine.hi)) ∧
      alpha*e.value+(1-alpha)*l.value+(price+transfer)*arcHi i ≤ cA)

structure Certificate where
  arc : Fin 64 → ArcRow
  angles : Array AngleRow
  index : Fin 64 → Fin 64 → ℕ
  lower : Fin 64 → LRow

def Certificate.angle (c : Certificate) (i j : Fin 64) : AngleRow :=
  c.angles.getD (c.index i j) ⟨0,⟨0,0⟩,⟨1,1⟩⟩

def check (c : Certificate) : Bool :=
  (List.finRange 64).all (fun i => checkArc i (c.arc i)) &&
  c.angles.toList.all checkAngle &&
  (List.finRange 64).all (fun j => checkL (radialLo j) (c.lower j)) &&
  (List.finRange 64).all (fun i => (List.finRange 64).all fun j =>
    decide (c.index i j < c.angles.size) &&
      checkAngle (c.angle i j) &&
      checkCell i j (c.arc i) (c.angle i j) (c.lower j))

private theorem cast_le_half {q : ℚ} (h : q ≤ 1 / 2) : (q : ℝ) ≤ 1 / 2 := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Rat.cast_mono (K := ℝ) h

theorem arc_sound (i : Fin 64) (c : ArcRow) (hc : checkArc i c = true)
    (a : ℝ) (ha : (arcLo i : ℝ) ≤ a ∧ a ≤ (arcHi i : ℝ)) :
    (c.radial : ℝ) ≤ ownerDistance a-1 := by
  have h := hc
  simp only [checkArc,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  rcases h with ⟨hs,hc,ha0,hahi,hahi2,hroot,hrootSq,hR,hlinear⟩
  have hsin := (sin_pi_contains (arcLo i) c.sineLo hs).1
  have hcos := (cos_pi_contains (arcHi i) c.cosineHi hc).1
  have ha0R : (0 : ℝ) ≤ arcLo i := by exact_mod_cast ha0
  have hahiR := cast_le_half hahi2
  have haNonneg : 0 ≤ a := ha0R.trans ha.1
  have hsinmono := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ Real.pi*(arcLo i : ℝ) by nlinarith [Real.pi_pos])
    (show Real.pi*a ≤ Real.pi/2 by nlinarith [Real.pi_pos,ha.2])
    (mul_le_mul_of_nonneg_left ha.1 Real.pi_pos.le)
  have hcosmono := Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le haNonneg)
    (show Real.pi*(arcHi i : ℝ) ≤ Real.pi by nlinarith [Real.pi_pos])
    (mul_le_mul_of_nonneg_left ha.2 Real.pi_pos.le)
  have hsin0 : 0 ≤ Real.sin (Real.pi*a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos,ha.2])
  have hsl : ((max 0 c.sineLo.lo : ℚ) : ℝ) ≤ Real.sin (Real.pi*a) := by
    rw [Rat.cast_max, Rat.cast_zero]
    exact max_le hsin0 (hsin.trans hsinmono)
  have hsl0 : (0 : ℝ) ≤ ((max 0 c.sineLo.lo : ℚ) : ℝ) := by
    exact_mod_cast (le_max_left (0 : ℚ) c.sineLo.lo)
  have hr0 : (0 : ℝ) ≤ c.rootUpper := by exact_mod_cast hroot
  have hUeq : (rationalU : ℝ) = U := by norm_num [rationalU, U]
  have hr2 : U^2 - (((max 0 c.sineLo.lo : ℚ) : ℝ))^2 ≤
      (c.rootUpper : ℝ)^2 := by
    simpa only [Rat.cast_sub, Rat.cast_pow, hUeq] using Rat.cast_mono (K := ℝ) hrootSq
  have hsquare : U^2-Real.sin (Real.pi*a)^2 ≤ (c.rootUpper : ℝ)^2 := by
    nlinarith
  have hsqrt : Real.sqrt (U^2-Real.sin (Real.pi*a)^2) ≤ (c.rootUpper : ℝ) := by
    have h := Real.sqrt_le_sqrt hsquare
    simpa only [Real.sqrt_sq hr0] using h
  have hlin : U*((c.radial : ℝ)+1) ≤ (c.cosineHi.lo : ℝ)-(c.rootUpper : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_sub, hUeq] using
      Rat.cast_mono (K := ℝ) hlinear
  have hU : 0 < U := by norm_num [U]
  have htotal : U*((c.radial : ℝ)+1) ≤
      Real.cos (Real.pi*a)-Real.sqrt (U^2-Real.sin (Real.pi*a)^2) := by
    linarith
  have hh := (le_div_iff₀ hU).2 (by nlinarith : ((c.radial : ℝ)+1)*U ≤
    Real.cos (Real.pi*a)-Real.sqrt (U^2-Real.sin (Real.pi*a)^2))
  change (c.radial : ℝ) ≤
    (Real.cos (Real.pi*a)-Real.sqrt (U^2-Real.sin (Real.pi*a)^2))/U-1
  linarith

theorem lower_sound (d : ℚ) (c : LRow) (hc : checkL d c = true)
    (x : ℝ) (hd : (d : ℝ) ≤ x) :
    Real.arcsin (1/x)/Real.pi ≤ (c.value : ℝ) := by
  have h := hc
  simp only [checkL,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd1,hv0,hv1⟩,h⟩ := h
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx : 0 < x := by linarith
  have hv0R : (0 : ℝ) ≤ c.value := by exact_mod_cast hv0
  have hv1R := cast_le_half hv1
  rcases h with hhalf | ⟨htrig,hprod⟩
  · have hv : (c.value : ℝ) = 1/2 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        congrArg (fun q : ℚ => (q : ℝ)) hhalf
    rw [hv]
    exact (div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.arcsin_le_pi_div_two (1/x)])
  · have hs := (sin_pi_contains c.value c.sine htrig).1
    have hp : (1 : ℝ) ≤ (d : ℝ)*(c.sine.lo : ℝ) := by exact_mod_cast hprod
    have hdpos : (0 : ℝ) < d := by linarith
    have hratio : 1/x ≤ Real.sin (Real.pi*(c.value : ℝ)) := by
      calc
        1/x ≤ 1/(d : ℝ) := one_div_le_one_div_of_le hdpos hd
        _ ≤ (c.sine.lo : ℝ) := (div_le_iff₀ hdpos).2 (by nlinarith)
        _ ≤ _ := hs
    have hdom : 1/x ∈ Set.Icc (-1 : ℝ) 1 := by
      have hq : 0 ≤ 1 / x := by positivity
      exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hq, (div_le_one hx).2 (by linarith)⟩
    have htheta : Real.pi*(c.value : ℝ) ∈
        Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
      constructor <;> nlinarith [Real.pi_pos]
    have h := (Real.arcsin_le_iff_le_sin hdom htheta).2 hratio
    exact (div_le_iff₀ Real.pi_pos).2 (by nlinarith)

theorem cell_sound (i j : Fin 64) (a : ArcRow) (e : AngleRow) (l : LRow)
    (haCheck : checkArc i a = true) (heCheck : checkAngle e = true)
    (hlCheck : checkL (radialLo j) l = true)
    (hCheck : checkCell i j a e l = true)
    (arc : ℝ) (harc : (arcLo i : ℝ) ≤ arc ∧ arc ≤ (arcHi i : ℝ))
    (x w : Point) (hw : ownerDistance arc-1 ≤ length w)
    (hx : (radialLo j : ℝ) ≤ length x ∧ length x ≤ (radialHi j : ℝ))
    (hrod : sqDist x w ≤ 1) :
    (alpha : ℝ)*(Geometry.Basic.VectorAngle.angle x w/Real.pi) +
      (1-(alpha : ℝ))*(Real.arcsin (1/length x)/Real.pi) +
        ((price+transfer : ℚ) : ℝ)*arc ≤ (cA : ℝ) := by
  have he := heCheck
  simp only [checkAngle,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at he
  obtain ⟨hes,hec,he0,he1⟩ := he
  have hsin := (sin_pi_contains e.value e.sine hes).1
  have hcos := cos_pi_contains e.value e.cosine hec
  have h := of_decide_eq_true hCheck
  rcases h with ⟨hgate,hbudget⟩
  have ha := haCheck
  simp only [checkArc,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ha
  have hR : (1 : ℝ) < a.radial := by exact_mod_cast ha.2.2.2.2.2.2.2.1
  have hD : (0 : ℝ) < radialHi j := by norm_num [radialHi]; positivity
  have he0R : (0 : ℝ) ≤ e.value := by exact_mod_cast he0
  have he1R := cast_le_half he1
  have gate : (1 : ℝ) ≤ (a.radial : ℝ)^2*
        Real.sin (Real.pi*(e.value : ℝ))^2 ∨
      ((radialHi j : ℝ) ≤ (a.radial : ℝ)*Real.cos (Real.pi*(e.value : ℝ)) ∧
        1 ≤ (a.radial : ℝ)^2+(radialHi j : ℝ)^2-
          2*(a.radial : ℝ)*(radialHi j : ℝ)*Real.cos (Real.pi*(e.value : ℝ))) := by
    rcases hgate with hgate | ⟨hgate,hquad⟩
    · left
      have hs0 : 0 ≤ Real.sin (Real.pi*(e.value : ℝ)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos])
      have hlow : ((max 0 e.sine.lo : ℚ) : ℝ) ≤
          Real.sin (Real.pi*(e.value : ℝ)) := by
        rw [Rat.cast_max, Rat.cast_zero]
        exact max_le hs0 hsin
      have hlow0 : (0 : ℝ) ≤ ((max 0 e.sine.lo : ℚ) : ℝ) := by
        exact_mod_cast (le_max_left (0 : ℚ) e.sine.lo)
      have hg : (1 : ℝ) ≤ (a.radial : ℝ)^2*
          (((max 0 e.sine.lo : ℚ) : ℝ))^2 := by exact_mod_cast hgate
      have hsq : (((max 0 e.sine.lo : ℚ) : ℝ))^2 ≤
          Real.sin (Real.pi*(e.value : ℝ))^2 := by nlinarith
      exact hg.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
    · right
      have hg : (radialHi j : ℝ) ≤ (a.radial : ℝ)*(e.cosine.lo : ℝ) := by
        exact_mod_cast hgate
      have hq : (1 : ℝ) ≤ (a.radial : ℝ)^2+(radialHi j : ℝ)^2-
          2*(a.radial : ℝ)*(radialHi j : ℝ)*(e.cosine.hi : ℝ) := by
        exact_mod_cast hquad
      refine ⟨hg.trans (mul_le_mul_of_nonneg_left hcos.1 (by linarith)),?_⟩
      have hm := mul_le_mul_of_nonneg_left hcos.2
        (show 0 ≤ 2*(a.radial : ℝ)*(radialHi j : ℝ) by positivity)
      linarith
  have heBound := DiskCovering.N21.Lower.Classification.RadialEndpoint.rod_angle_cap hR hD ⟨he0R,he1R⟩
    ((arc_sound i a haCheck arc harc).trans hw) hx.2 hrod gate
  have hlBound := lower_sound (radialLo j) l hlCheck (length x) hx.1
  have hp : (0 : ℝ) ≤ ((price+transfer : ℚ) : ℝ) := by norm_num [price,transfer]
  have ha0 : (0 : ℝ) ≤ alpha := by norm_num [alpha]
  have ha1 : (0 : ℝ) ≤ 1-(alpha : ℝ) := by norm_num [alpha]
  have hb : (alpha : ℝ)*(e.value : ℝ)+(1-(alpha : ℝ))*(l.value : ℝ)+
      ((price+transfer : ℚ) : ℝ)*(arcHi i : ℝ) ≤ (cA : ℝ) := by
    exact_mod_cast hbudget
  have hE := mul_le_mul_of_nonneg_left heBound ha0
  have hL := mul_le_mul_of_nonneg_left hlBound ha1
  have hP := mul_le_mul_of_nonneg_left harc.2 hp
  linarith

/-- The Boolean gate exposes only checks for the actual rows used by a
specified cell. Default array lookups are never used without being checked. -/
theorem check_facts (c : Certificate) (hc : check c = true) :
    (∀ i, checkArc i (c.arc i) = true) ∧
    (∀ j, checkL (radialLo j) (c.lower j) = true) ∧
    (∀ i j, checkAngle (c.angle i j) = true ∧
      checkCell i j (c.arc i) (c.angle i j) (c.lower j) = true) := by
  have h := hc
  simp only [check,Bool.and_eq_true,and_assoc] at h
  obtain ⟨ha,_hangles,hl,hcells⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro i
    exact List.all_eq_true.mp ha i (by simp)
  · intro j
    exact List.all_eq_true.mp hl j (by simp)
  · intro i j
    have hi := List.all_eq_true.mp hcells i (by simp)
    have hij := List.all_eq_true.mp hi j (by simp)
    simp only [Bool.and_eq_true,and_assoc] at hij
    exact hij.2

/-- Uniform closed cells cover the entire interval, including all cuts and
both endpoints. This fact is independent of the executable data. -/
theorem uniform_cover (N : ℕ) (hN : 0 < N) (lo hi x : ℝ)
    (hx : lo ≤ x ∧ x ≤ hi) :
    ∃ i : Fin N,
      lo+(hi-lo)*(i.val : ℝ)/(N : ℝ) ≤ x ∧
      x ≤ lo+(hi-lo)*((i.val : ℝ)+1)/(N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hex : ∃ k : ℕ, k < N ∧
      x ≤ lo+(hi-lo)*((k : ℝ)+1)/(N : ℝ) := by
    refine ⟨N-1,by omega,?_⟩
    have he : (((N-1 : ℕ) : ℝ)+1)=(N : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [he]
    have heq : lo+(hi-lo)*(N : ℝ)/(N : ℝ)=hi := by
      field_simp [hN0]
      ring
    rw [heq]
    exact hx.2
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  change k < N ∧ x ≤ lo+(hi-lo)*((k : ℝ)+1)/(N : ℝ) at hk
  refine ⟨⟨k,hk.1⟩,?_,hk.2⟩
  change lo+(hi-lo)*(k : ℝ)/(N : ℝ) ≤ x
  by_cases hz : k=0
  · simpa [hz] using hx.1
  · by_contra! hbad
    have hk1 : 1 ≤ k := by omega
    have he : (((k-1 : ℕ) : ℝ)+1)=(k : ℝ) := by
      rw [Nat.cast_sub hk1]
      norm_num
    have hp : k-1 < N ∧ x ≤ lo+(hi-lo)*(((k-1 : ℕ) : ℝ)+1)/(N : ℝ) := by
      rw [he]
      exact ⟨by omega,hbad.le⟩
    have hmin : k ≤ k-1 := Nat.find_min' hex hp
    omega

theorem arc_cover (a : ℝ) (ha : 0 ≤ a ∧ a ≤ (A : ℝ)) :
    ∃ i : Fin 64, (arcLo i : ℝ) ≤ a ∧ a ≤ (arcHi i : ℝ) := by
  obtain ⟨i,hi0,hi1⟩ := uniform_cover 64 (by decide) 0 (A : ℝ) a ha
  refine ⟨i,?_,?_⟩
  · simpa [arcLo] using hi0
  · simpa [arcHi] using hi1

theorem radial_cover (d : ℝ) (hd : 1 ≤ d ∧ d ≤ 3) :
    ∃ j : Fin 64, (radialLo j : ℝ) ≤ d ∧ d ≤ (radialHi j : ℝ) := by
  obtain ⟨j,hj0,hj1⟩ := uniform_cover 64 (by decide) 1 3 d hd
  refine ⟨j,?_,?_⟩
  · norm_num [radialLo] at hj0 ⊢
    linarith
  · norm_num [radialHi] at hj1 ⊢
    linarith

/-- Continuous soundness of every point of the 64×64 closed rectangle,
not merely a check at the sampled corners. -/
theorem sound (c : Certificate) (hc : check c = true)
    (arc : ℝ) (harc : 0 ≤ arc ∧ arc ≤ (A : ℝ))
    (x w : Point) (hw : ownerDistance arc-1 ≤ length w)
    (hx : 1 ≤ length x ∧ length x ≤ 3)
    (hrod : sqDist x w ≤ 1) :
    (alpha : ℝ)*(Geometry.Basic.VectorAngle.angle x w/Real.pi) +
      (1-(alpha : ℝ))*(Real.arcsin (1/length x)/Real.pi) +
        ((price+transfer : ℚ) : ℝ)*arc ≤ (cA : ℝ) := by
  obtain ⟨i,hi⟩ := arc_cover arc harc
  obtain ⟨j,hj⟩ := radial_cover (length x) hx
  obtain ⟨ha,hl,he⟩ := check_facts c hc
  exact cell_sound i j (c.arc i) (c.angle i j) (c.lower j)
    (ha i) (he i j).1 (hl j) (he i j).2 arc hi x w hw hj hrod


end DiskCovering.N21.Lower.Classification.B14EarGrid

