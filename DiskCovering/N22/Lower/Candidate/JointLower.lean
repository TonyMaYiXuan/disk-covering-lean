module

public import DiskCovering.N22.Lower.Candidate.FourierAudit
public import DiskCovering.N22.Lower.Candidate.JointAngles

@[expose] public section

/-!
Complete energy lower-bound consumer for the actual candidate topology.

The geometric input is a one-turn lift of the fourteen actual boundary
anchors, with the common arc cap.  Centers and face witnesses are unrestricted.
All network weights, exact Schur response, exact stationarity, interval bounds,
and the pinned Gram certificate are instantiated in the preceding modules.

No energy lower bound, matrix positivity, symmetry of the competitor, or
optimality assumption is included in CyclicLift.
-/

namespace DiskCovering.N22.Lower.Candidate.Joint
open Root (anchors halfAngle)
open scoped BigOperators
open DiskCovering.N22.Lower.Candidate.Joint.Angles
open DiskCovering.N22.Lower.Energy.CosineIntegralRemainder
noncomputable section

structure CyclicLift (Q : Fin 14 → Point) where
  angle : Fin 15 → ℝ
  point : ∀ i : Fin 14,Q i=(Real.cos (angle i.castSucc),Real.sin (angle i.castSucc))
  one_turn : angle 14=angle 0+2*Real.pi
  gap_nonneg : ∀ i : Fin 14,0≤angle i.succ-angle i.castSucc
  gap_upper : ∀ i : Fin 14,angle i.succ-angle i.castSucc≤2*Real.pi*(Gram.arcCap:ℝ)

def CyclicLift.theta {Q : Fin 14 → Point} (L : CyclicLift Q) (i : Fin 14) : ℝ :=
  L.angle i.castSucc

def lowIndex (i j : Fin 14) : Fin 14 := ⟨min i.val j.val,
  lt_of_le_of_lt (min_le_left _ _) i.isLt⟩
def highIndex (i j : Fin 14) : Fin 14 := ⟨max i.val j.val,
  (max_lt_iff).mpr ⟨i.isLt,j.isLt⟩⟩

def shortPair (ψ : Fin 14 → ℝ) (i j : Fin 14) : ℝ :=
  if Nat.dist i.val j.val≤7 then ψ (highIndex i j)-ψ (lowIndex i j)
  else 2*Real.pi-(ψ (highIndex i j)-ψ (lowIndex i j))

def CyclicLift.displacement {Q : Fin 14 → Point} (L : CyclicLift Q) (i : Fin 14) : ℝ :=
  L.theta i-phase i-(L.theta 0-phase 0)

theorem CyclicLift.displacement_zero {Q : Fin 14 → Point} (L : CyclicLift Q) :
    L.displacement 0=0 := by simp [CyclicLift.displacement]

set_option maxHeartbeats 600000 in
theorem reference_pair_bounds (i j : Fin 14) :
    0≤shortPair phase i j ∧ shortPair phase i j≤Real.pi*(referenceUpper i j:ℝ) := by
  have hb0 := beta_pos
  have hbh := beta_lt_halfAngle
  have hbl := beta_bounds.1
  have hbu := beta_bounds.2
  dsimp [halfAngle] at hbh
  norm_num [Gram.betaLo,Gram.betaHi] at hbl hbu
  constructor <;> fin_cases i <;> fin_cases j <;>
    norm_num [shortPair,Nat.dist,lowIndex,highIndex,phase,referenceUpper,steps,start,
      halfAngle,Gram.betaLo,Gram.betaHi] <;>
    linarith [Real.pi_pos]

theorem CyclicLift.target_pair_bounds {Q : Fin 14 → Point} (L : CyclicLift Q)
    (i j : Fin 14) :
    0≤shortPair L.theta i j ∧ shortPair L.theta i j≤Real.pi*(targetUpper i j:ℝ) := by
  let cap : ℝ := 2*Real.pi*(Gram.arcCap:ℝ)
  have segment (a : ℕ) (ha : a < 15) :
      ∀ b, a ≤ b → ∀ hb : b < 15,
        0 ≤ L.angle ⟨b,hb⟩ - L.angle ⟨a,ha⟩ ∧
        L.angle ⟨b,hb⟩ - L.angle ⟨a,ha⟩ ≤ ((b-a : ℕ):ℝ) * cap := by
    intro b hab
    induction b, hab using Nat.le_induction with
    | base =>
      intro hb
      simp
    | succ b hab ih =>
      intro hb
      have hbp : b < 15 := by omega
      have hs := ih hbp
      let k : Fin 14 := ⟨b,by omega⟩
      have hk0 : 0 ≤ L.angle ⟨b+1,hb⟩ - L.angle ⟨b,hbp⟩ := L.gap_nonneg k
      have hk1 : L.angle ⟨b+1,hb⟩ - L.angle ⟨b,hbp⟩ ≤ cap := L.gap_upper k
      have hlen : b+1-a = b-a+1 := by omega
      have hcast : ((b+1-a : ℕ):ℝ) = ((b-a : ℕ):ℝ)+1 := by
        rw [hlen,Nat.cast_add,Nat.cast_one]
      constructor
      · linarith [hs.1]
      · rw [hcast]
        linarith [hs.2]
  let lo := min i.val j.val
  let hi := max i.val j.val
  have hlo : lo < 15 := by dsimp [lo]; omega
  have hhi : hi < 15 := by dsimp [hi]; omega
  have horder : lo ≤ hi := by dsimp [lo,hi]; omega
  have hdist : Nat.dist i.val j.val = hi-lo := by dsimp [lo,hi,Nat.dist]; omega
  by_cases hs : Nat.dist i.val j.val ≤ 7
  · have hsteps : steps i j = hi-lo := by
      unfold steps
      rw [min_eq_left (by omega),hdist]
    rw [shortPair,ite_eq_left hs,targetUpper,hsteps]
    have h := segment lo hlo hi horder hhi
    change 0 ≤ L.angle ⟨hi,hhi⟩ - L.angle ⟨lo,hlo⟩ ∧
      L.angle ⟨hi,hhi⟩ - L.angle ⟨lo,hlo⟩ ≤ Real.pi*(2*((hi-lo:ℕ):ℚ)*Gram.arcCap : ℚ)
    refine ⟨h.1,?_⟩
    push_cast
    exact h.2.trans_eq (by dsimp [cap]; ring)
  · have hsteps : steps i j = lo+(14-hi) := by
      unfold steps
      rw [min_eq_right (by omega)]
      omega
    rw [shortPair,ite_eq_right hs,targetUpper,hsteps]
    have hleft := segment 0 (by decide) lo (Nat.zero_le _) hlo
    have hright := segment hi hhi 14 (by omega) (by decide)
    change 0 ≤ 2*Real.pi-(L.angle ⟨hi,hhi⟩-L.angle ⟨lo,hlo⟩) ∧
      2*Real.pi-(L.angle ⟨hi,hhi⟩-L.angle ⟨lo,hlo⟩) ≤
        Real.pi*(2*((lo+(14-hi):ℕ):ℚ)*Gram.arcCap : ℚ)
    have hsum : 2*Real.pi-(L.angle ⟨hi,hhi⟩-L.angle ⟨lo,hlo⟩) =
        (L.angle ⟨lo,hlo⟩-L.angle 0)+(L.angle 14-L.angle ⟨hi,hhi⟩) := by
      rw [L.one_turn]
      ring
    rw [hsum]
    refine ⟨add_nonneg hleft.1 hright.1,?_⟩
    simp only [Nat.sub_zero] at hleft
    push_cast
    exact (add_le_add hleft.2 hright.2).trans_eq (by dsimp [cap]; ring)

set_option maxHeartbeats 600000 in
theorem shortPair_cos (ψ : Fin 14 → ℝ) (i j : Fin 14) :
    Real.cos (shortPair ψ i j)=Real.cos (ψ i-ψ j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [shortPair,Nat.dist,lowIndex,highIndex,Real.cos_sub] <;> ring

theorem circle_sqDist (a b : ℝ) :
    sqDist (Real.cos a,Real.sin a) (Real.cos b,Real.sin b)=2-2*Real.cos (a-b) := by
  have ha := Real.sin_sq_add_cos_sq a
  have hb := Real.sin_sq_add_cos_sq b
  rw [Real.cos_sub]
  dsimp [sqDist]
  nlinarith

theorem reference_pair_distance (i j : Fin 14) :
    sqDist (anchors i) (anchors j)=2-2*Real.cos (shortPair phase i j) := by
  rw [anchor_phase,anchor_phase,circle_sqDist,shortPair_cos]

theorem CyclicLift.target_pair_distance {Q : Fin 14 → Point} (L : CyclicLift Q)
    (i j : Fin 14) : sqDist (Q i) (Q j)=2-2*Real.cos (shortPair L.theta i j) := by
  rw [L.point,L.point,circle_sqDist,shortPair_cos]
  rfl

set_option maxHeartbeats 600000 in
theorem CyclicLift.short_step_square {Q : Fin 14 → Point} (L : CyclicLift Q)
    (i j : Fin 14) :
    (shortPair L.theta i j-shortPair phase i j)^2=(L.displacement i-L.displacement j)^2 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [shortPair,Nat.dist,lowIndex,highIndex,CyclicLift.displacement] <;> ring

set_option maxHeartbeats 600000 in
theorem CyclicLift.short_linear {Q : Fin 14 → Point} (L : CyclicLift Q)
    (i j : Fin 14) :
    Real.sin (shortPair phase i j)*(shortPair L.theta i j-shortPair phase i j)=
      Real.sin (phase i-phase j)*(L.displacement i-L.displacement j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [shortPair,Nat.dist,lowIndex,highIndex,CyclicLift.displacement,Real.sin_sub] <;>
    ring_nf <;> simp

/-- Exact per-anchor tangential force balance of the true Schur response. -/
theorem boundary_sine_balance (i : Fin 14) :
    (∑ j,Schur.boundary i j*Real.sin (phase i-phase j))=0 := by
  have hf := Schur.boundary_candidate_force i
  have hx := congrArg Prod.fst hf
  have hy := congrArg Prod.snd hf
  have htan : -(Real.sin (phase i))*Schur.scalarForce Schur.boundary
        (fun j => (anchors j).1) i+
      Real.cos (phase i)*Schur.scalarForce Schur.boundary
        (fun j => (anchors j).2) i=0 := by
    change Schur.scalarForce Schur.boundary (fun j => (anchors j).1) i=b*(anchors i).1 at hx
    change Schur.scalarForce Schur.boundary (fun j => (anchors j).2) i=b*(anchors i).2 at hy
    rw [hx,hy]
    simp only [anchor_phase]
    ring
  have hid :
      -(Real.sin (phase i))*Schur.scalarForce Schur.boundary (fun j => (anchors j).1) i+
        Real.cos (phase i)*Schur.scalarForce Schur.boundary (fun j => (anchors j).2) i =
      ∑ j,Schur.boundary i j*Real.sin (phase i-phase j) := by
    unfold Schur.scalarForce
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [anchor_phase,Real.sin_sub]
    ring
  exact hid.symm.trans htan

theorem boundary_linear_zero (u : Fin 14 → ℝ) :
    (∑ i,∑ j,Schur.boundary i j*Real.sin (phase i-phase j)*(u i-u j))=0 := by
  have hfirst : (∑ i,∑ j,Schur.boundary i j*Real.sin (phase i-phase j)*u i)=0 := by
    simp_rw [← Finset.sum_mul,boundary_sine_balance,zero_mul,Finset.sum_const_zero]
  have hsecond : (∑ i,∑ j,Schur.boundary i j*Real.sin (phase i-phase j)*u j)=
      -(∑ i,∑ j,Schur.boundary i j*Real.sin (phase i-phase j)*u i) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Schur.boundary_good.1 j i,Real.sin_sub,Real.sin_sub]
    ring
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [hsecond,hfirst]
  ring

def CyclicLift.remainder {Q : Fin 14 → Point} (L : CyclicLift Q) (i j : Fin 14) : ℝ :=
  coefficient (shortPair phase i j) (shortPair L.theta i j)

theorem CyclicLift.remainder_lower {Q : Fin 14 → Point} (L : CyclicLift Q) (i j : Fin 14) :
    (Gram.mu i j:ℝ)≤L.remainder i j :=
  coefficient_lower i j (reference_pair_bounds i j).1 (reference_pair_bounds i j).2
    (L.target_pair_bounds i j).1 (L.target_pair_bounds i j).2

/-- Exact second-order identity; the constant is the exact 14*b and the
linear term vanishes by the proved force balance, before using intervals. -/
theorem CyclicLift.boundary_energy_identity {Q : Fin 14 → Point} (L : CyclicLift Q) :
    DiskCovering.Energy.Graph.networkEnergy Schur.boundary Q=14*b+
      (1/2:ℝ)*∑ i,∑ j,Schur.boundary i j*L.remainder i j*
        (L.displacement i-L.displacement j)^2 := by
  have hpair (i j : Fin 14) :
      sqDist (Q i) (Q j)=sqDist (anchors i) (anchors j)+
        2*Real.sin (phase i-phase j)*(L.displacement i-L.displacement j)+
        L.remainder i j*(L.displacement i-L.displacement j)^2 := by
    have hr := remainder_identity (shortPair phase i j) (shortPair L.theta i j)
    rw [L.short_step_square,L.short_linear] at hr
    rw [L.target_pair_distance,reference_pair_distance]
    change _ = _+_+coefficient (shortPair phase i j) (shortPair L.theta i j)*_ at ⊢
    nlinarith
  have he : DiskCovering.Energy.Graph.networkEnergy Schur.boundary Q=
      DiskCovering.Energy.Graph.networkEnergy Schur.boundary anchors+
      (∑ i,∑ j,Schur.boundary i j*Real.sin (phase i-phase j)*(L.displacement i-L.displacement j))+
      (1/2:ℝ)*∑ i,∑ j,Schur.boundary i j*L.remainder i j*(L.displacement i-L.displacement j)^2 := by
    unfold DiskCovering.Energy.Graph.networkEnergy
    simp_rw [hpair,mul_add,Finset.sum_add_distrib]
    have hfactor :
        (∑ i,∑ j,Schur.boundary i j*(2*Real.sin (phase i-phase j)*
          (L.displacement i-L.displacement j))) =
        2*(∑ i,∑ j,Schur.boundary i j*Real.sin (phase i-phase j)*
          (L.displacement i-L.displacement j)) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hfactor]
    have hlast :
        (∑ i,∑ j,Schur.boundary i j*(L.remainder i j*(L.displacement i-L.displacement j)^2)) =
        ∑ i,∑ j,Schur.boundary i j*L.remainder i j*(L.displacement i-L.displacement j)^2 := by
      simp_rw [mul_assoc]
    rw [hlast]
    ring
  rw [Schur.boundary_candidate_energy,boundary_linear_zero] at he
  simpa using he

theorem CyclicLift.boundary_energy_lower {Q : Fin 14 → Point} (L : CyclicLift Q) :
    14*b≤DiskCovering.Energy.Graph.networkEnergy Schur.boundary Q := by
  have hquadratic := Gram.quadratic_le_remainder Schur.boundary L.remainder
    Intervals.boundary_contains Schur.boundary_good.2.2 L.remainder_lower
    L.displacement
  have hquad := (FourierAudit.grounded_lower L.displacement L.displacement_zero).trans hquadratic
  have hnonneg : 0≤(1/28000 : ℝ)*∑ i : Fin 13,(L.displacement i.succ)^2 := by
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [L.boundary_energy_identity]
  linarith

/-- Sharp candidate topology lower bound for every geometric realization of
the 28 common face witnesses and the actual 14 cyclic anchor-owner pairs. -/
theorem radius_le_of_cyclicLift {r : ℝ} (hr : 0≤r) (D : DistanceInterface r)
    (L : CyclicLift D.anchor) : radius≤r := by
  apply radius_le_of_energy_lower hr D
  exact L.boundary_energy_lower.trans (Schur.boundary_energy_le D)

/-- Geometric consumer using the natural covering-disk bound 2*arcsin(r).
The rational cap is discharged internally from the same actual radius. -/
theorem radius_le_of_arc_lift {r : ℝ} (hr : 0≤r) (D : DistanceInterface r)
    (θ : Fin 15 → ℝ)
    (hpoint : ∀ i : Fin 14,D.anchor i=(Real.cos (θ i.castSucc),Real.sin (θ i.castSucc)))
    (hturn : θ 14=θ 0+2*Real.pi)
    (hgap0 : ∀ i : Fin 14,0≤θ i.succ-θ i.castSucc)
    (hgap : ∀ i : Fin 14,θ i.succ-θ i.castSucc≤2*Real.arcsin r) : radius≤r := by
  by_cases h : radius≤r
  · exact h
  · have hrr : r≤radius := le_of_not_ge h
    apply radius_le_of_cyclicLift hr D
    refine ⟨θ,hpoint,hturn,hgap0,?_⟩
    intro i
    calc
      θ i.succ-θ i.castSucc≤2*Real.arcsin r := hgap i
      _ ≤ 2*(Real.pi*(Gram.arcCap:ℝ)) :=
        mul_le_mul_of_nonneg_left (Angles.arcsin_le_cap hr hrr) (by norm_num)
      _ = 2*Real.pi*(Gram.arcCap:ℝ) := by ring


end
end DiskCovering.N22.Lower.Candidate.Joint
