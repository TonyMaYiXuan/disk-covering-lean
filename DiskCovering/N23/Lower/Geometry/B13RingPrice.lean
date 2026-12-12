module

public import DiskCovering.N23.Lower.Geometry.B13PhysicalFan
public import DiskCovering.N23.Lower.Geometry.SeamData
public import DiskCovering.N23.Lower.Geometry.B13StarLoss

@[expose] public section

/-! A thirteen-owner ring retains its actual centers and actual common
boundary switches. The only global angular datum is the shared winding
identity. Positive polar gaps, the edge prices, and their complete sum are
derived here. The choice of marked owners is a finite combinatorial input. -/
namespace DiskCovering.N23.Lower.Geometry.B13RingPrice
open Root (U U_lt_half gapCap upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length sqNorm)

open Set DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.N23.Lower.Geometry.SeamGeometry DiskCovering.N23.Lower.Geometry.SeamTransport DiskCovering.N23.Lower.Geometry.B13FanPrice
open scoped BigOperators
noncomputable section

structure Ring where
  center : Fin 13→Point
  next : Equiv.Perm (Fin 13)
  witness : Fin 13→Point
  center_disk : ∀ i,sqNorm (center i)≤1
  witness_unit : ∀ i,sqNorm (witness i)=1
  left_rod : ∀ i,sqDist (witness i) (center i)≤U^2
  right_rod : ∀ i,sqDist (witness i) (center (next i))≤U^2
  winding : ∑ i,DiskCovering.Geometry.Basic.SignedAngle.value (center i) (center (next i))=2*Real.pi

def Ring.gap (R : Ring) (i : Fin 13) : ℝ := DiskCovering.Geometry.Basic.SignedAngle.value (R.center i) (R.center (R.next i))
def Ring.theta (R : Ring) (i : Fin 13) : ℝ := parameter (length (R.center i))
def Ring.area (R : Ring) : ℝ := ∑ i,triangleArea (0,0) (R.center i) (R.center (R.next i))

theorem Ring.radial_mem (R : Ring) (i : Fin 13) : length (R.center i)∈Icc (1-U) 1 :=
  radial_mem_of_unit_witness (R.center_disk i) (R.witness_unit i) (R.left_rod i)

theorem Ring.theta_mem (R : Ring) (i : Fin 13) : R.theta i∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain :=
  parameter_mem (R.radial_mem i)

theorem Ring.gap_cap (R : Ring) (i : Fin 13) : R.gap i≤2*Real.pi*(gapCap : ℝ) := by
  have hh := physical_angle_le (R.center_disk i) (R.center_disk (R.next i))
    (R.witness_unit i) (R.left_rod i) (R.right_rod i)
  have hc₀ := phase_cap (R.theta_mem i)
  have hc₁ := phase_cap (R.theta_mem (R.next i))
  have hgap : R.gap i ≤ DiskCovering.Geometry.Basic.VectorAngle.angle (R.center i) (R.center (R.next i)) := by
    rw [Ring.gap]
    exact (le_abs_self _).trans_eq (DiskCovering.Geometry.Basic.SignedAngle.abs_value _ _)
  dsimp only [Ring.theta] at hc₀ hc₁
  linarith

theorem Ring.gap_lower (R : Ring) (i : Fin 13) : minGap≤R.gap i :=
  thirteen_gap_lower R.gap R.gap_cap R.winding i

theorem Ring.angle_eq_gap (R : Ring) (i : Fin 13) :
    DiskCovering.Geometry.Basic.VectorAngle.angle (R.center i) (R.center (R.next i))=R.gap i := by
  have hh := DiskCovering.Geometry.Basic.SignedAngle.abs_value (R.center i) (R.center (R.next i))
  have hpos : 0 < DiskCovering.Geometry.Basic.SignedAngle.value (R.center i) (R.center (R.next i)) :=
    minGap_pos.trans_le (R.gap_lower i)
  rw [abs_of_pos hpos] at hh
  exact hh.symm

theorem Ring.angle_sum (R : Ring) :
    (∑ i,DiskCovering.Geometry.Basic.VectorAngle.angle (R.center i) (R.center (R.next i)))=2*Real.pi := by
  simp_rw [R.angle_eq_gap]
  exact R.winding

theorem Ring.cross_pos (R : Ring) (i : Fin 13) : 0<cross (R.center i) (R.center (R.next i)) := by
  have h₀ : 0<length (R.center i) := by linarith [(R.radial_mem i).1,U_lt_half]
  have h₁ : 0<length (R.center (R.next i)) := by linarith [(R.radial_mem (R.next i)).1,U_lt_half]
  have hg0 := minGap_pos.trans_le (R.gap_lower i)
  have hgpi : R.gap i<Real.pi := by
    have hc := R.gap_cap i
    have hq : (gapCap : ℝ)<1/2 := by norm_num [gapCap]
    nlinarith [Real.pi_pos]
  rw [DiskCovering.Geometry.Basic.SignedAngle.cross_value]
  exact mul_pos (mul_pos h₀ h₁) (Real.sin_pos_of_pos_of_lt_pi hg0 hgpi)

theorem Ring.edge_lower (R : Ring) (k : DiskCovering.N23.Lower.Geometry.SeamSupport.Kind) (i : Fin 13) :
    DiskCovering.N23.Lower.Geometry.SeamSupport.value k (R.theta i) (R.theta (R.next i))≤
      actualValue k (R.center i) (R.center (R.next i)) :=
  actual_lower k (R.center_disk i) (R.center_disk (R.next i)) (R.witness_unit i)
    (R.left_rod i) (R.right_rod i) (by rw [R.angle_eq_gap];exact R.gap_lower i)

def cML : ℝ := -70462858079/250000000000
def cLL : ℝ := -184366371133/500000000000

theorem ml_box {x y : ℝ} (hx : x∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain) (hy : y∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain) :
    cML≤DiskCovering.N23.Lower.Geometry.SeamSupport.ml x y := by
  have hp : ∀ i : Fin 2,(![x,y] i)∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain := by intro i;fin_cases i <;> assumption
  have hh := DiskCovering.N23.Lower.Geometry.SeamCertificate.mlCert.sound DiskCovering.N23.Lower.Geometry.SeamCertificate.ml_checked ![x,y] hp
  simpa [DiskCovering.N23.Lower.Geometry.SeamCertificate.mlCert,SeamCertificate.Cert.edges,DiskCovering.N23.Lower.Geometry.SeamSupport.total,DiskCovering.N23.Lower.Geometry.SeamSupport.value,cML] using hh

theorem ll_box {x y : ℝ} (hx : x∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain) (hy : y∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain) :
    cLL≤DiskCovering.N23.Lower.Geometry.SeamSupport.ll x y := by
  have hp : ∀ i : Fin 2,(![x,y] i)∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain := by intro i;fin_cases i <;> assumption
  have hh := DiskCovering.N23.Lower.Geometry.SeamCertificate.llCert.sound DiskCovering.N23.Lower.Geometry.SeamCertificate.ll_checked ![x,y] hp
  simpa [DiskCovering.N23.Lower.Geometry.SeamCertificate.llCert,SeamCertificate.Cert.edges,DiskCovering.N23.Lower.Geometry.SeamSupport.total,DiskCovering.N23.Lower.Geometry.SeamSupport.value,cLL] using hh

def Ring.kind (R : Ring) (M : Finset (Fin 13)) (i : Fin 13) : DiskCovering.N23.Lower.Geometry.SeamSupport.Kind :=
  if i∈M then .mlLeft else if R.next i∈M then .mlRight else .ll

def Ring.NoAdjacent (R : Ring) (M : Finset (Fin 13)) : Prop := ∀ i∈M,R.next i∉M

def charge (o l : Point) : ℝ := p*U^2*actualBeta o l+q*U^2*actualGamma o l

def Ring.fanBudget (R : Ring) (i : Fin 13) : ℝ :=
  U^2*(2918765/10^6+q*Real.pi)-charge (R.center i) (R.center (R.next.symm i))-
    charge (R.center i) (R.center (R.next i))

theorem Ring.kind_edge_lower (R : Ring) (M : Finset (Fin 13))
    (hM : R.NoAdjacent M) (i : Fin 13) :
    cLL+(if i∈M then cML-cLL else 0)+(if R.next i∈M then cML-cLL else 0)≤
      actualValue (R.kind M i) (R.center i) (R.center (R.next i)) := by
  have hx := R.theta_mem i
  have hy := R.theta_mem (R.next i)
  by_cases hi : i∈M
  · have hn := hM i hi
    have hh := (ml_box hx hy).trans (R.edge_lower .mlLeft i)
    simpa [Ring.kind,hi,hn] using hh
  · by_cases hj : R.next i∈M
    · have hh := (ml_box hy hx).trans (R.edge_lower .mlRight i)
      simpa [Ring.kind,hi,hj,DiskCovering.N23.Lower.Geometry.SeamSupport.value] using hh
    · have hh := (ll_box hx hy).trans (R.edge_lower .ll i)
      simpa [Ring.kind,hi,hj] using hh

theorem Ring.edge_sum_lower (R : Ring) (M : Finset (Fin 13)) (hM : R.NoAdjacent M) :
    2*(M.card : ℝ)*cML+(13-2*(M.card : ℝ))*cLL≤
      ∑ i,actualValue (R.kind M i) (R.center i) (R.center (R.next i)) := by
  have hh := Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>R.kind_edge_lower M hM i)
  have hi : (∑ i : Fin 13,if i∈M then cML-cLL else 0)=(M.card : ℝ)*(cML-cLL) := by simp; ring
  have hj := Equiv.sum_comp R.next (fun i=>if i∈M then cML-cLL else 0)
  simp only [Finset.sum_add_distrib] at hh
  rw [hj,hi] at hh
  norm_num at hh
  nlinarith

theorem Ring.edge_expansion (R : Ring) (M : Finset (Fin 13))
    (hM : R.NoAdjacent M) (i : Fin 13) :
    actualValue (R.kind M i) (R.center i) (R.center (R.next i))=
      triangleArea (0,0) (R.center i) (R.center (R.next i))-
      DiskCovering.N23.Lower.Geometry.SeamSupport.lambda*DiskCovering.Geometry.Basic.VectorAngle.angle (R.center i) (R.center (R.next i))+
      (if i∈M then charge (R.center i) (R.center (R.next i)) else 0)+
      (if R.next i∈M then charge (R.center (R.next i)) (R.center i) else 0) := by
  by_cases hi : i∈M
  · have hn := hM i hi
    simp only [Ring.kind,hi,hn,ite_true,ite_false,actualValue,charge]
    ring
  · by_cases hj : R.next i∈M
    · simp only [Ring.kind,hi,hj,ite_true,ite_false,actualValue,charge]
      rw [actual_beta_symm (R.center (R.next i)) (R.center i)]
      ring
    · simp [Ring.kind,hi,hj,actualValue]

theorem Ring.price_identity (R : Ring) (M : Finset (Fin 13)) (hM : R.NoAdjacent M) :
    (∑ i,actualValue (R.kind M i) (R.center i) (R.center (R.next i)))=
      R.area-2*Real.pi*DiskCovering.N23.Lower.Geometry.SeamSupport.lambda+(M.card : ℝ)*U^2*(2918765/10^6+q*Real.pi)-
        ∑ i∈M,R.fanBudget i := by
  have hleft : (∑ i : Fin 13,if i∈M then charge (R.center i) (R.center (R.next i)) else 0)=
      ∑ i∈M,charge (R.center i) (R.center (R.next i)) := by simp
  have hright : (∑ i : Fin 13,if R.next i∈M then charge (R.center (R.next i)) (R.center i) else 0)=
      ∑ i∈M,charge (R.center i) (R.center (R.next.symm i)) := by
    have hh := Equiv.sum_comp R.next
      (fun i=>if i∈M then charge (R.center i) (R.center (R.next.symm i)) else 0)
    simpa using hh
  simp_rw [R.edge_expansion M hM]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,R.angle_sum,hleft,hright]
  unfold Ring.fanBudget Ring.area
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

def lowerBudget (m : ℕ) : ℝ :=
  2*Real.pi*DiskCovering.N23.Lower.Geometry.SeamSupport.lambda+2*(m : ℝ)*cML+(13-2*(m : ℝ))*cLL-
    (m : ℝ)*U^2*(2918765/10^6+q*Real.pi)

theorem Ring.area_minus_fans_lower (R : Ring) (M : Finset (Fin 13)) (hM : R.NoAdjacent M) :
    lowerBudget M.card≤R.area-∑ i∈M,R.fanBudget i := by
  have hh := R.edge_sum_lower M hM
  rw [R.price_identity M hM] at hh
  unfold lowerBudget
  linarith

theorem sqrt_three_upper : Real.sqrt (3 : ℝ)≤1732050808/10^9 := by
  have hs := Real.sq_sqrt (show (0 : ℝ)≤3 by norm_num)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  nlinarith

theorem low_degree_budget_five :
    21*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral*U^2-U^2/2<lowerBudget 5 := by
  have hs := sqrt_three_upper
  unfold lowerBudget DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral cML cLL q DiskCovering.N23.Lower.Geometry.SeamSupport.lambda U upperRadiusQ
  norm_num
  nlinarith [Real.pi_gt_d20]

theorem low_degree_budget_six :
    19*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral*U^2-U^2/2<lowerBudget 6 := by
  have hs := sqrt_three_upper
  unfold lowerBudget DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral cML cLL q DiskCovering.N23.Lower.Geometry.SeamSupport.lambda U upperRadiusQ
  norm_num
  nlinarith [Real.pi_gt_d20]

/-- The finite low-degree face-union estimate is the only area hypothesis.
Its required strict margin is proved from the actual edge-price sum here. -/
theorem Ring.low_degree_excludes (R : Ring) (M : Finset (Fin 13))
    (hM : R.NoAdjacent M) (hcount : M.card=5 ∨ M.card=6)
    (harea : R.area≤(∑ i∈M,R.fanBudget i)+
      (31-2*(M.card : ℝ))*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral*U^2-U^2/2) : False := by
  have hlo := R.area_minus_fans_lower M hM
  rcases hcount with hc | hc
  · rw [hc] at hlo harea
    norm_num at harea
    linarith [low_degree_budget_five]
  · rw [hc] at hlo harea
    norm_num at harea
    linarith [low_degree_budget_six]

/-- Any fixed-cut network whose endpoints agree with the real owner cycle
is applied to the same physical center vector. The reference values in the
certificate are never substituted for these centers. -/
theorem Ring.fixed_network_lower (R : Ring) (D : DiskCovering.N23.Lower.Geometry.SeamCertificate.Cert 13 13)
    (checked : D.check=true)
    (hleft : ∀ i,(D.edges i).left=i) (hright : ∀ i,(D.edges i).right=R.next i) :
    (D.floor : ℝ)≤∑ i,actualValue (D.edges i).kind (R.center i) (R.center (R.next i)) := by
  have hc := D.sound checked R.theta R.theta_mem
  have hb := Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>R.edge_lower (D.edges i).kind i)
  have he : DiskCovering.N23.Lower.Geometry.SeamSupport.total D.edges R.theta=
      ∑ i,DiskCovering.N23.Lower.Geometry.SeamSupport.value (D.edges i).kind (R.theta i) (R.theta (R.next i)) := by
    unfold DiskCovering.N23.Lower.Geometry.SeamSupport.total
    apply Finset.sum_congr rfl
    intro i _
    rw [hleft,hright]
  rw [he] at hc
  exact hc.trans hb

end
end DiskCovering.N23.Lower.Geometry.B13RingPrice
