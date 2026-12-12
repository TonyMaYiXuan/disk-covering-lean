module

public import DiskCovering.N14.Upper.Regions
public import DiskCovering.Geometry.Wheel.PolarChordDistance
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import DiskCovering.Energy.Analytic.GapSimplex
public import DiskCovering.Geometry.Radial.BoundaryPhase
meta import DiskCovering.N14.Upper.Regions
meta import DiskCovering.Geometry.Wheel.PolarChordDistance
meta import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Energy.Analytic.GapSimplex
meta import DiskCovering.Geometry.Radial.BoundaryPhase

@[expose] public section
/-! A genuine ordered angular lift of the same root16 anchors. The lift is
constructed from its two first-quadrant anchors and the literal D2 frame.
The cap is checked by rational trigonometry and the actual common-owner rods. -/
namespace DiskCovering.N14.Root.AngleDomain
open Geometry.Basic (Rotation sqDist_eq sqNorm vsmul)
open scoped BigOperators
open PolynomialSemantics Realization
open Geometry.Wheel.PolarChordDistance

noncomputable section

def alpha : ℝ := Real.arccos (actualPoint 0).1
def beta : ℝ := Real.arccos (actualPoint 1).1

def turnCap : ℝ := 2691/25000
def slack : ℝ := 10*turnCap-1

private theorem point_zero : actualPoint 0 =
    (radius*Real.sqrt chartVariable*Program.c.eval chartVariable, radius) := by
  norm_num [actualPoint, framePoint, coefficientPoint, Program.point, Program.points, Expr.eval, vsmul]
  ring

private theorem point_one : actualPoint 1 =
    (radius*Real.sqrt chartVariable*(Program.u+Program.a).eval chartVariable,
      radius*(Program.v+1-Program.b).eval chartVariable) := by
  norm_num [actualPoint, framePoint, coefficientPoint, Program.point, Program.points, Expr.eval, vsmul]
  ring

private theorem first_signs_check : checkLower 0
    [Program.c, Program.u+Program.a, Program.v+1-Program.b,
     Program.c-(Program.u+Program.a)] = true := by native_decide

private theorem first_signs :
    0 < (actualPoint 0).1 ∧ 0 < (actualPoint 0).2 ∧
    0 < (actualPoint 1).1 ∧ 0 < (actualPoint 1).2 ∧
    (actualPoint 1).1 < (actualPoint 0).1 := by
  have hc : 0 < Program.c.eval chartVariable := by
    simpa only [Rat.cast_zero] using checkLower_sound 0 _ first_signs_check _ (by simp)
  have hq : 0 < (Program.u+Program.a).eval chartVariable := by
    simpa only [Rat.cast_zero] using checkLower_sound 0 _ first_signs_check _ (by simp)
  have hy : 0 < (Program.v+1-Program.b).eval chartVariable := by
    simpa only [Rat.cast_zero] using checkLower_sound 0 _ first_signs_check _ (by simp)
  have hx : (Program.u+Program.a).eval chartVariable < Program.c.eval chartVariable := by
    have h := checkLower_sound 0 _ first_signs_check
      (Program.c-(Program.u+Program.a)) (by simp)
    simp only [Expr.eval_sub,Rat.cast_zero] at h
    linarith
  rw [point_zero, point_one]
  have hs := mul_pos radius_pos chartVariable_sqrt_pos
  exact ⟨mul_pos hs hc, radius_pos, mul_pos hs hq, mul_pos radius_pos hy,
    mul_lt_mul_of_pos_left hx hs⟩

private theorem quadrant_angle (p : Point) (hp : sqNorm p = 1)
    (hx : 0 < p.1) (hy : 0 < p.2) :
    0 < Real.arccos p.1 ∧ Real.arccos p.1 < Real.pi/2 ∧
    polarPoint 1 (Real.arccos p.1) = p := by
  have hs : p.1^2+p.2^2=1 := hp
  have hxx : -1 ≤ p.1 ∧ p.1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg p.2, sq_nonneg (p.1+1), sq_nonneg (p.1-1)]
  have hcos : Real.cos (Real.arccos p.1) = p.1 := Real.cos_arccos hxx.1 hxx.2
  have hsin : Real.sin (Real.arccos p.1) = p.2 := by
    rw [Real.sin_arccos, show 1-p.1^2=p.2^2 by nlinarith,
      Real.sqrt_sq_eq_abs, abs_of_pos hy]
  have hnonneg := Real.arccos_nonneg p.1
  have hlepi := Real.arccos_le_pi p.1
  have hpos : 0 < Real.arccos p.1 := by
    by_contra! hn
    have he : Real.arccos p.1=0 := le_antisymm hn hnonneg
    rw [he, Real.sin_zero] at hsin
    linarith
  have hhalf : Real.arccos p.1 < Real.pi/2 := by
    by_contra! hn
    by_cases he : Real.arccos p.1=Real.pi/2
    · rw [he, Real.cos_pi_div_two] at hcos
      linarith
    · have hlt : Real.pi/2 < Real.arccos p.1 := by rcases lt_or_eq_of_le hn with h | h; exact h; exact (he h.symm).elim
      have hh := Real.cos_lt_cos_of_nonneg_of_le_pi
        (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi/2) hlepi hlt
      rw [Real.cos_pi_div_two, hcos] at hh
      linarith
  exact ⟨hpos,hhalf,Prod.ext (by simpa [polarPoint] using hcos) (by simpa [polarPoint] using hsin)⟩

 theorem alpha_spec : 0 < alpha ∧ alpha < Real.pi/2 ∧ polarPoint 1 alpha = actualPoint 0 :=
  quadrant_angle _ (anchor_sqNorm 0) first_signs.1 first_signs.2.1

 theorem beta_spec : 0 < beta ∧ beta < Real.pi/2 ∧ polarPoint 1 beta = actualPoint 1 :=
  quadrant_angle _ (anchor_sqNorm 1) first_signs.2.2.1 first_signs.2.2.2.1

 theorem alpha_lt_beta : alpha < beta := by
  have ha := alpha_spec
  have hb := beta_spec
  have hcosA := congrArg Prod.fst ha.2.2
  have hcosB := congrArg Prod.fst hb.2.2
  simp only [polarPoint, one_mul] at hcosA hcosB
  by_contra! hn
  by_cases he : alpha=beta
  · rw [he,hcosB] at hcosA
    linarith [first_signs.2.2.2.2]
  · have hlt : beta < alpha := by rcases lt_or_eq_of_le hn with h | h; exact h; exact (he h.symm).elim
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi hb.1.le
      (by linarith [ha.2.1,Real.pi_pos] : alpha ≤ Real.pi) hlt
    rw [hcosA,hcosB] at h
    linarith [first_signs.2.2.2.2]

/-- The final entry is the repeated first anchor one full turn later. -/
def rawAngle (i : ℕ) : ℝ :=
  match i with
  | 0 => alpha | 1 => beta | 2 => Real.pi/2 | 3 => Real.pi-beta | 4 => Real.pi-alpha
  | 5 => Real.pi+alpha | 6 => Real.pi+beta | 7 => 3*Real.pi/2
  | 8 => 2*Real.pi-beta | 9 => 2*Real.pi-alpha | _ => 2*Real.pi+alpha

def theta (i : Fin 10) : ℝ := rawAngle i.val-alpha
def gap (i : Fin 10) : ℝ := rawAngle (i.val+1)-rawAngle i.val

theorem gap_pos (i : Fin 10) : 0 < gap i := by
  have ha := alpha_spec
  have hb := beta_spec
  have hab := alpha_lt_beta
  fin_cases i <;> norm_num [gap,rawAngle] <;> linarith [Real.pi_pos]

theorem gap_lt_pi (i : Fin 10) : gap i < Real.pi := by
  have ha := alpha_spec
  have hb := beta_spec
  have hab := alpha_lt_beta
  fin_cases i <;> norm_num [gap,rawAngle] <;> linarith [Real.pi_pos]

theorem gap_sum : (∑ i : Fin 10, gap i) = 2*Real.pi := by
  simp [gap,rawAngle,Fin.sum_univ_succ]
  ring

theorem theta_zero : theta 0 = 0 := by simp [theta,rawAngle]

private def literalAnchors (q0 q1 : Point) (i : Fin 10) : Point :=
  match i.val with
  | 0 => q0 | 1 => q1 | 2 => (0,1) | 3 => (-q1.1,q1.2) | 4 => (-q0.1,q0.2)
  | 5 => (-q0.1,-q0.2) | 6 => (-q1.1,-q1.2) | 7 => (0,-1)
  | 8 => (q1.1,-q1.2) | _ => (q0.1,-q0.2)

private theorem literal_binding (i : Fin 10) :
    actualPoint i.val = literalAnchors (actualPoint 0) (actualPoint 1) i := by
  have hR := inverseRadius_mul_radius
  fin_cases i <;>
    norm_num [literalAnchors, actualPoint, framePoint, coefficientPoint, Program.point,
      Program.points, Expr.eval, vsmul] <;>
    (try constructor) <;> solve | ring | nlinarith only [hR]

 theorem raw_represents (i : Fin 10) : polarPoint 1 (rawAngle i.val) = actualPoint i.val := by
  have ha := alpha_spec.2.2
  have hb := beta_spec.2.2
  have hca := congrArg Prod.fst ha
  have hsa := congrArg Prod.snd ha
  have hcb := congrArg Prod.fst hb
  have hsb := congrArg Prod.snd hb
  simp only [polarPoint,one_mul] at hca hsa hcb hsb
  rw [literal_binding i]
  have hthree : 3*Real.pi/2=Real.pi+Real.pi/2 := by ring
  fin_cases i <;>
    simp [rawAngle,literalAnchors,polarPoint,hthree,Real.cos_add,Real.sin_add,
      Real.cos_sub,Real.sin_sub,hca,hsa,hcb,hsb]

 theorem raw_next_represents (i : Fin 10) :
    polarPoint 1 (rawAngle (i.val+1)) = actualPoint ((i.val+1)%10) := by
  by_cases hi : i.val < 9
  · have hj : i.val+1<10 := by omega
    simpa only [Nat.mod_eq_of_lt hj] using raw_represents (⟨i.val+1,hj⟩ : Fin 10)
  · have he : i.val=9 := by omega
    rw [he]
    simpa [rawAngle,polarPoint,Real.cos_add,Real.sin_add] using alpha_spec.2.2

private theorem cap_cos_check :
    Exact.Interval.RationalTrig.checkCosTurn (2691/25000) 0 (97485014163/125000000000) = true := by
  native_decide

private theorem cap_margin_check :
    2*Input.radiusHi^2+(97485014163/125000000000 : ℚ) < 1 := by
  decide +kernel

 theorem cap_margin : 2*radius^2 + Real.cos (2*Real.pi*turnCap) < 1 := by
  have hc := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ cap_cos_check).2
  have hm : 2*(Input.radiusHi : ℝ)^2+(97485014163/125000000000 : ℝ) < 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr cap_margin_check
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,
      Rat.cast_ofNat,Rat.cast_one] using h
  have hs : radius^2 ≤ (Input.radiusHi : ℝ)^2 :=
    pow_le_pow_left₀ radius_pos.le radius_isRadius.2.1.le 2
  have hc' : Real.cos (2*Real.pi*turnCap) ≤ (97485014163/125000000000 : ℝ) := by
    simpa only [turnCap,Rat.cast_div,Rat.cast_ofNat] using hc
  nlinarith only [hc',hm,hs]

 theorem gap_le_cap (i : Fin 10) : gap i ≤ 2*Real.pi*turnCap := by
  let j : Fin 10 := ⟨(i.val+1)%10,Nat.mod_lt _ (by norm_num)⟩
  have hd := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
    (Upper.next_owner_rod i).le (Upper.owner_rod j).le
  have hdist : sqDist (actualPoint i.val) (actualPoint ((i.val+1)%10)) =
      2-2*Real.cos (gap i) := by
    rw [← raw_represents i, ← raw_next_represents i, sqDist_eq,
      sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint]
    dsimp [gap]
    ring
  change sqDist (actualPoint i.val) (actualPoint ((i.val+1)%10)) ≤ 4*radius^2 at hd
  rw [hdist] at hd
  by_contra! hn
  have hcap : 0 ≤ 2*Real.pi*turnCap := by
    have := Real.pi_pos
    norm_num [turnCap]
    positivity
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hcap (gap_lt_pi i).le hn
  nlinarith only [hc,hd,cap_margin]

/-- The common rotation used by the energy certificate, with q0 at (1,0). -/
def rootRotation : Rotation := Geometry.Basic.Rotation.align (actualPoint 0)
  (by have h := anchor_sqNorm 0; change sqNorm (actualPoint 0)=1 at h; rw [h]; norm_num)

 theorem normalized_represents (i : Fin 10) :
    rootRotation.apply (actualPoint i.val) = (Real.cos (theta i),Real.sin (theta i)) := by
  have h0 := alpha_spec.2.2
  have hi := raw_represents i
  have hc0 := congrArg Prod.fst h0
  have hs0 := congrArg Prod.snd h0
  have hci := congrArg Prod.fst hi
  have hsi := congrArg Prod.snd hi
  simp only [polarPoint,one_mul] at hc0 hs0 hci hsi
  have hu := anchor_sqNorm (0 : Fin 10)
  change sqNorm (actualPoint 0)=1 at hu
  ext <;> simp only [rootRotation,Geometry.Basic.Rotation.apply,Geometry.Basic.Rotation.align,hu,Real.sqrt_one,
    div_one,theta,Real.cos_sub,Real.sin_sub,hc0,hs0,hci,hsi] <;> ring

 theorem actualPoint_anchor (i : Fin 10) : actualPoint i.val = anchors i :=
  actualPoint_node ⟨i.val,by omega⟩

 theorem normalized_anchor (i : Fin 10) :
    rootRotation.apply (anchors i) = (Real.cos (theta i),Real.sin (theta i)) := by
  rw [← actualPoint_anchor]
  exact normalized_represents i

/-- Consecutive gaps in turns, with the closing gap retained. -/
def arc (i : Fin 10) : ℝ := gap i/(2*Real.pi)

 theorem arc_nonneg (i : Fin 10) : 0 ≤ arc i :=
  div_nonneg (gap_pos i).le (by positivity)

 theorem arc_le_cap (i : Fin 10) : arc i ≤ turnCap := by
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).mpr
  simpa only [mul_comm turnCap] using gap_le_cap i

 theorem arc_sum : (∑ i : Fin 10, arc i) = 1 := by
  unfold arc
  rw [← Finset.sum_div,gap_sum,div_self (by positivity : 2*Real.pi≠0)]

 theorem theta_prefix (j : Fin 10) :
    theta j = 2*Real.pi*(∑ i : Fin 10, if i<j then arc i else 0) := by
  have hprefix : (∑ i : Fin 10, if i<j then gap i else 0)=theta j := by
    simpa only [Fin.lt_def,Geometry.Radial.BoundaryPhase.gap,gap,theta,
      show rawAngle 0=alpha from rfl] using
      Geometry.Radial.BoundaryPhase.prefix_gap 10 rawAngle j.val j.isLt.le
  rw [Finset.mul_sum]
  calc
    _ = ∑ i : Fin 10, if i<j then gap i else 0 := hprefix.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs
      · dsimp only [arc]
        field_simp [Real.pi_ne_zero]
      · simp

end
end DiskCovering.N14.Root.AngleDomain
