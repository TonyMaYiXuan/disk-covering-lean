module

public import DiskCovering.N23.Lower.Geometry.B13FanPrice
public import DiskCovering.N23.Lower.Geometry.StarPriceData

@[expose] public section

/-! The B13 local deficit ledger. Every angle price is already proved on
its continuous domain. The aggregation lemmas count each listed face once;
extracting the appropriate actual face unions remains a separate topology
obligation and is not included as a conclusion of this file. -/
namespace DiskCovering.N23.Lower.Geometry.B13StarLoss
open DiskCovering.Geometry.Basic (cross vsub)

open scoped BigOperators
open DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.N23.Lower.Geometry.TrianglePrice DiskCovering.N23.Lower.Geometry.B13FanPrice
noncomputable section

def equilateral : ℝ := 3*Real.sqrt 3/4
def halfPlus : ℝ := 1873267674/10^9
def halfMinus : ℝ := 822290067/10^9
def etaPlus : ℝ := 1848228578/10^9
def etaMinus : ℝ := 839590857/10^9
def basePair : ℝ := 2918765/10^6
def extraPair : ℝ := 4036462347/10^9

theorem half_positive (theta : ℝ) (h : theta∈Set.Icc (0 : ℝ) Real.pi) :
    DiskCovering.N23.Lower.Geometry.StarPrice.F theta+(1/2)*theta≤halfPlus := by
  have hh := DiskCovering.N23.Lower.Geometry.StarPrice.halfPlusCert.sound DiskCovering.N23.Lower.Geometry.StarPrice.halfPlus_checked theta h
  norm_num [DiskCovering.N23.Lower.Geometry.StarPrice.halfPlusCert,halfPlus] at hh ⊢
  exact hh

theorem half_negative (theta : ℝ) (h : theta∈Set.Icc (0 : ℝ) Real.pi) :
    DiskCovering.N23.Lower.Geometry.StarPrice.F theta+(-1/2)*theta≤halfMinus := by
  have hh := DiskCovering.N23.Lower.Geometry.StarPrice.halfMinusCert.sound DiskCovering.N23.Lower.Geometry.StarPrice.halfMinus_checked theta h
  norm_num [DiskCovering.N23.Lower.Geometry.StarPrice.halfMinusCert,halfMinus] at hh ⊢
  exact hh

theorem eta_positive (theta : ℝ) (h : theta∈Set.Icc (0 : ℝ) Real.pi) :
    DiskCovering.N23.Lower.Geometry.StarPrice.F theta+eta*theta≤etaPlus := by
  have hh := DiskCovering.N23.Lower.Geometry.StarPrice.etaPlusCert.sound DiskCovering.N23.Lower.Geometry.StarPrice.etaPlus_checked theta h
  norm_num [DiskCovering.N23.Lower.Geometry.StarPrice.etaPlusCert,etaPlus,eta] at hh ⊢
  exact hh

theorem eta_negative (theta : ℝ) (h : theta∈Set.Icc (0 : ℝ) Real.pi) :
    DiskCovering.N23.Lower.Geometry.StarPrice.F theta+(-eta)*theta≤etaMinus := by
  have hh := DiskCovering.N23.Lower.Geometry.StarPrice.etaMinusCert.sound DiskCovering.N23.Lower.Geometry.StarPrice.etaMinus_checked theta h
  norm_num [DiskCovering.N23.Lower.Geometry.StarPrice.etaMinusCert,etaMinus,eta] at hh ⊢
  exact hh

/-- Generic good-face budget, again on the entire triangle domain. -/
theorem normalized_equilateral (a b c : ℝ) (h : angleDomain a b c) :
    normalizedArea a b c≤equilateral := by
  have hroot := Real.sq_sqrt (show (0 : ℝ)≤3 by norm_num)
  have hroot0 := Real.sqrt_nonneg (3 : ℝ)
  have hroot3 := congrArg (fun x : ℝ => Real.sqrt 3*x) hroot
  have ha : Real.pi/3∈Set.Icc (0 : ℝ) (Real.pi/2) := by
    constructor <;> linarith [Real.pi_pos]
  have hacute : acutePrice 0 0 (Real.pi/3) (Real.pi/3) (Real.pi/3)≤equilateral := by
    simp only [acutePrice,sub_self,add_zero,zero_mul,abs_zero,mul_zero]
    unfold normalizedArea equilateral
    rw [Real.sin_pi_div_three]
    nlinarith [hroot3]
  have hsmall : obtuseSmall 0≤equilateral := by unfold obtuseSmall equilateral;nlinarith
  have hlarge : obtuseLarge 0 0≤equilateral := by unfold obtuseLarge equilateral;nlinarith
  have hh := all_angles (p:=0) (q:=0) h (by norm_num) (by norm_num) (by norm_num)
    ha ha ha (by ring) hacute hsmall hlarge
  simpa only [zero_mul,add_zero] using hh

theorem actual_equilateral {a b c o : Point} {R r : ℝ}
    (hR : 0≤R) (hr : 0≤r) (hRr : R≤r)
    (ha : sqDist a o=R^2) (hb : sqDist b o=R^2) (hc : sqDist c o=R^2)
    (hne : cross (vsub b a) (vsub c a)≠0) : triangleArea a b c≤r^2*equilateral := by
  have hh := DiskCovering.N23.Lower.Geometry.TrianglePrice.actual_price (p:=0) (q:=0) hR hr hRr ha hb hc hne
    (fun A B C hd => by simpa only [zero_mul,add_zero] using normalized_equilateral A B C hd)
  simpa only [zero_mul,add_zero,mul_zero] using hh

private theorem sqrt_three_lower : (1732050807/10^9 : ℝ)<Real.sqrt 3 := by
  have h := Real.sq_sqrt (show (0 : ℝ)≤3 by norm_num)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  nlinarith

/-- A common tangent gives a sufficient four-star loss; the exact maximum
4 is unnecessary for the B13 argument. -/
theorem four_loss : 1/2<4*equilateral-(4*halfPlus-Real.pi) := by
  unfold equilateral halfPlus
  nlinarith [sqrt_three_lower,Real.pi_gt_d20]

theorem five_loss : 1/4<5*equilateral-(5*halfPlus-Real.pi) := by
  unfold equilateral halfPlus
  nlinarith [sqrt_three_lower,Real.pi_gt_d20]

theorem adjacent_five_loss :
    1/2<8*equilateral-(6*halfPlus+2*halfMinus-Real.pi) := by
  unfold equilateral halfPlus halfMinus
  nlinarith [sqrt_three_lower,Real.pi_gt_d20]

theorem preserved_ear_loss :
    1/4<basePair+3*equilateral-(extraPair+3*etaPlus-2*eta*Real.pi) := by
  unfold equilateral basePair extraPair etaPlus eta
  nlinarith [sqrt_three_lower,Real.pi_gt_d20]

theorem preserved_adjacent_loss :
    1/2<basePair+6*equilateral-(extraPair+4*etaPlus+2*etaMinus-2*eta*Real.pi) := by
  unfold equilateral basePair extraPair etaPlus etaMinus eta
  nlinarith [sqrt_three_lower,Real.pi_gt_d20]

/-- Price two specified vertices of the same actual good face once. -/
theorem shared_face_price {a b c o : Point} {R r price Cminus : ℝ}
    (hR : 0≤R) (hr : 0≤r) (hRr : R≤r)
    (ha : sqDist a o=R^2) (hb : sqDist b o=R^2) (hc : sqDist c o=R^2)
    (hne : cross (vsub b a) (vsub c a)≠0)
    (negative : ∀ theta∈Set.Icc (0 : ℝ) Real.pi,
      DiskCovering.N23.Lower.Geometry.StarPrice.F theta+(-price)*theta≤Cminus) :
    triangleArea a b c+r^2*price*(angle (vsub b a) (vsub c a)+
      angle (vsub c b) (vsub a b))≤r^2*(Cminus+price*Real.pi) := by
  have hprice : ∀ A B C : ℝ,angleDomain A B C →
      normalizedArea A B C+price*A+price*B≤Cminus+price*Real.pi := by
    intro A B C hd
    have hd' : angleDomain C A B := ⟨hd.2.2.1,hd.1,hd.2.1,by linarith [hd.2.2.2]⟩
    have hf := DiskCovering.N23.Lower.Geometry.StarPrice.normalizedArea_le_F hd'
    have hn := negative C hd.2.2.1
    have he : normalizedArea C A B=normalizedArea A B C := by unfold normalizedArea;ring
    rw [he] at hf
    have hs := congrArg (fun t : ℝ => price*t) hd.2.2.2
    nlinarith
  have hh := DiskCovering.N23.Lower.Geometry.TrianglePrice.actual_price hR hr hRr ha hb hc hne hprice
  nlinarith

/-- The actual star sum theorem provides the left input for either degree. -/
theorem four_area_loss {A r : ℝ} (hr : 0<r)
    (h : A≤r^2*(4*halfPlus-Real.pi)) : A<r^2*(4*equilateral-1/2) := by
  have hm := mul_lt_mul_of_pos_left four_loss (sq_pos_of_pos hr)
  nlinarith

theorem five_area_loss {A r : ℝ} (hr : 0<r)
    (h : A≤r^2*(5*halfPlus-Real.pi)) : A<r^2*(5*equilateral-1/4) := by
  have hm := mul_lt_mul_of_pos_left five_loss (sq_pos_of_pos hr)
  nlinarith

/-- Six single-mark faces and two shared faces form the actual eight-face
union of two adjacent degree-five stars. Their angles total 4π. -/
theorem adjacent_five_area_loss {r : ℝ} (hr : 0<r)
    (singleArea singleAngle : Fin 6→ℝ) (sharedArea sharedAngle : Fin 2→ℝ)
    (single : ∀ i,singleArea i+r^2/2*singleAngle i≤r^2*halfPlus)
    (shared : ∀ i,sharedArea i+r^2/2*sharedAngle i≤r^2*(halfMinus+Real.pi/2))
    (angles : (∑ i,singleAngle i)+(∑ i,sharedAngle i)=4*Real.pi) :
    (∑ i,singleArea i)+(∑ i,sharedArea i)<r^2*(8*equilateral-1/2) := by
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => single i)
  have hh := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => shared i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs hh
  have he := congrArg (fun x : ℝ => r^2/2*x) angles
  have hm := mul_lt_mul_of_pos_left adjacent_five_loss (sq_pos_of_pos hr)
  nlinarith

/-- Preserve the original half-chord and exterior-turn prices when the
pair is a degree-five ear leaf. The three remaining faces occur once. -/
theorem preserved_ear_area_loss {r pairArea pairAngle halfChord exterior : ℝ}
    (hr : 0<r) (restArea restAngle : Fin 3→ℝ)
    (pair : pairArea+r^2*(p+eta)*pairAngle<r^2*(extraPair+q*exterior))
    (rest : ∀ i,restArea i+r^2*eta*restAngle i≤r^2*etaPlus)
    (angles : pairAngle+(∑ i,restAngle i)=2*Real.pi)
    (chord : halfChord≤pairAngle) :
    pairArea+(∑ i,restArea i)<
      r^2*(basePair-p*halfChord+q*exterior+3*equilateral-1/4) := by
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => rest i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  have he := congrArg (fun x : ℝ => r^2*eta*x) angles
  have hp : 0≤p := by norm_num [p]
  have hm := mul_le_mul_of_nonneg_left chord (mul_nonneg (sq_nonneg r) hp)
  have hl := mul_lt_mul_of_pos_left preserved_ear_loss (sq_pos_of_pos hr)
  nlinarith

/-- The pair, four singly marked faces, and two shared faces are the
8-face union. Both actual stars' angles total 4π, with no repeated area. -/
theorem preserved_adjacent_area_loss {r pairArea pairAngle halfChord exterior : ℝ}
    (hr : 0<r) (singleArea singleAngle : Fin 4→ℝ) (sharedArea sharedAngle : Fin 2→ℝ)
    (pair : pairArea+r^2*(p+eta)*pairAngle<r^2*(extraPair+q*exterior))
    (single : ∀ i,singleArea i+r^2*eta*singleAngle i≤r^2*etaPlus)
    (shared : ∀ i,sharedArea i+r^2*eta*sharedAngle i≤r^2*(etaMinus+eta*Real.pi))
    (angles : pairAngle+(∑ i,singleAngle i)+(∑ i,sharedAngle i)=4*Real.pi)
    (chord : halfChord≤pairAngle) :
    pairArea+(∑ i,singleArea i)+(∑ i,sharedArea i)<
      r^2*(basePair-p*halfChord+q*exterior+6*equilateral-1/2) := by
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => single i)
  have hh := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => shared i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs hh
  have he := congrArg (fun x : ℝ => r^2*eta*x) angles
  have hp : 0≤p := by norm_num [p]
  have hm := mul_le_mul_of_nonneg_left chord (mul_nonneg (sq_nonneg r) hp)
  have hl := mul_lt_mul_of_pos_left preserved_adjacent_loss (sq_pos_of_pos hr)
  nlinarith

end
end DiskCovering.N23.Lower.Geometry.B13StarLoss
