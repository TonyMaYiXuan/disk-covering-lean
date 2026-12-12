module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Lower.Candidate.Force.All
public import DiskCovering.N30.Lower.Candidate.FractionCheck
meta import DiskCovering.N30.Lower.Candidate.Force.All
meta import DiskCovering.N30.Lower.Candidate.FractionCheck

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Stress
open Root (radius)
open Force.Stress (forceCongruence)

open Upper DiskCovering.Exact.Interval
open scoped BigOperators

theorem homogeneous_checks : (∀ f : Contact, ∀ d : Axis, DiskCovering.N30.Lower.Candidate.FractionCheck.equalAtRoot
      ((shape f).den.times (component (nodeExpr f) d)) (component (shape f).q d) = true) ∧
    (∀ e : Rod, let f := contactIndex e; DiskCovering.N30.Lower.Candidate.FractionCheck.equalAtRoot
      ((shape f).baryDen.times (selectedFraction f (slot e))) ((shape f).bary (slot e)) = true) ∧
    (∀ f : Contact, (shape f).common.safe && DiskCovering.N30.Lower.Exact.RationalProgram.nonzeroCheck (shape f).common.box) ∧
    (∀ f : Contact, DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation
      ((shape f).common.diff (shape (representative (orbit.getD f.val 0))).common) (.rat 0) 0 = true) := by
  native_decide

noncomputable abbrev z0 := Root.exactRoot
noncomputable def arm (e : Rod) (d : Axis) : ℝ :=
  (component (siteExpr (vertex (contactIndex e) (slot e))) d).val z0 -
    (component (nodeExpr (contactIndex e)) d).val z0

noncomputable def fraction (e : Rod) : ℝ := (selectedFraction (contactIndex e) (slot e)).val z0
noncomputable def orbitDen (k : Level) : ℝ := (shape (representative k)).common.val z0

theorem orbitDen_ne (k : Level) : orbitDen k ≠ 0 := by
  obtain ⟨hs,hn⟩ := Bool.and_eq_true_iff.mp (homogeneous_checks.2.2.1 (representative k))
  exact DiskCovering.N30.Lower.Exact.RationalProgram.nonzeroCheck_sound hn (Formula.sound Root.exactRoot_spec _ hs)

theorem denominator_agrees (e : Rod) : (shape (contactIndex e)).common.val z0 = orbitDen (selectLevel e) := by
  have h := DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation_sound Root.exactRoot_spec (homogeneous_checks.2.2.2 (contactIndex e))
  change (shape (contactIndex e)).common.val z0 + -orbitDen (selectLevel e) = 0 at h
  linarith

theorem degree_binding (e : Rod) (d : Axis) :
    (degreeNumerator e d).val z0 = orbitDen (selectLevel e)*fraction e*arm e d := by
  let f := contactIndex e
  let a := shape f
  let c := siteExpr (vertex f (slot e))
  have hq := DiskCovering.N30.Lower.Candidate.FractionCheck.equalAtRoot_sound Root.exactRoot_spec (homogeneous_checks.1 f d)
  have hb := DiskCovering.N30.Lower.Candidate.FractionCheck.equalAtRoot_sound Root.exactRoot_spec (homogeneous_checks.2.1 e)
  change a.den.val z0*(component (nodeExpr f) d).val z0 = (component a.q d).val z0 at hq
  change a.baryDen.val z0*fraction e = (a.bary (slot e)).val z0 at hb
  rw [← denominator_agrees]
  have hh : (component (subExpr (scalePair a.den c) a.q) d).val z0 =
      a.den.val z0*(component c d).val z0 - (component a.q d).val z0 := by
    by_cases hd : d=0 <;> simp [component,hd,subExpr,scalePair,Formula.diff,Formula.val,sub_eq_add_neg]
  change (a.bary (slot e)).val z0*a.den.val z0*(component (subExpr (scalePair a.den c) a.q) d).val z0 =
    a.baryDen.val z0*a.den.val z0*a.den.val z0*fraction e*
    ((component c d).val z0 - (component (nodeExpr f) d).val z0)
  rw [hh,← hb,← hq]
  ring

noncomputable def groupForce (i : Site) (d : Axis) (k : Level) : ℝ :=
  ∑ e : Rod, if incidence i k e then fraction e*arm e d else 0

theorem group_binding (i : Site) (d : Axis) (k : Level) :
    (groupNumerator i d k).val z0 = orbitDen k*groupForce i d k := by
  rw [groupNumerator,fsum_val,groupForce, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : incidence i k e = true
  · have hk := (of_decide_eq_true h : vertex (contactIndex e) (slot e) = i ∧ selectLevel e = k).2
    simp only [ite_eq_left h,degree_binding,hk,mul_assoc]
  · simp [h,Formula.val]

theorem orbit_balance (i : Site) (d : Axis) (k : Level) :
    -(derivative k).val z0 * groupForce i d k / (orbitSize k : ℝ) =
    (signQ i d : ℝ)/(countQ i d : ℝ)*radius*
      (partialLevel k (Fin.castAdd 12 (directionFin i d))).val z0 := by
  have hh := forceCongruence i d k
  simp only [forceRow,Formula.diff,Formula.val,group_binding,Rat.cast_neg,Rat.cast_mul] at hh
  change -(countQ i d : ℝ)*(derivative k).val z0*(orbitDen k*groupForce i d k) +
    -((signQ i d : ℝ)*(orbitSize k : ℝ)*radius*
      (partialLevel k (Fin.castAdd 12 (directionFin i d))).val z0*orbitDen k) = 0 at hh
  have h1 : (countQ i d : ℝ) ≠ 0 := by exact_mod_cast (count_checks.1 i d).ne'
  have h2 : (orbitSize k : ℝ) ≠ 0 := by exact_mod_cast (count_checks.2.1 k).ne'
  field_simp [h1,h2]
  apply mul_right_cancel₀ (orbitDen_ne k)
  linear_combination hh

theorem cartesian_force_sum (i : Site) (d : Axis) :
    (∑ e : Rod, if vertex (contactIndex e) (slot e) = i then rootWeight e * arm e d else 0) = 0 := by
  let w (k : Level) := Root.exactRoot (Fin.natAdd 16 k)
  let g (k : Level) := (derivative k).val z0
  have hw (e : Rod) : rootWeight e = -(1/(orbitSize (selectLevel e) : ℝ))*
      (w (selectLevel e)*g (selectLevel e))*fraction e := by
    simp only [rootWeight,rawWeight,contactWeight,weightedDerivative,Formula.val,selectLevel,
      orbitSize,fraction,w,g,z0,Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  calc
    _ = ∑ e : Rod, ∑ k : Level, if selectLevel e=k then
        (if vertex (contactIndex e) (slot e)=i then rootWeight e * arm e d else 0) else 0 := by simp
    _ = ∑ k : Level, ∑ e : Rod, if selectLevel e=k then
        (if vertex (contactIndex e) (slot e)=i then rootWeight e * arm e d else 0) else 0 := Finset.sum_comm
    _ = ∑ k : Level, w k*(-g k * groupForce i d k/(orbitSize k : ℝ)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [show w k*(-g k*groupForce i d k/(orbitSize k : ℝ)) =
        (w k*(-g k)/(orbitSize k : ℝ))*groupForce i d k by ring, groupForce, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : selectLevel e=k <;> by_cases hv : vertex (contactIndex e) (slot e)=i <;>
        simp [incidence,h,hv,hw,div_eq_mul_inv]; ring
    _ = (signQ i d : ℝ)/(countQ i d : ℝ)*radius*
        (∑ k : Level, w k*(partialLevel k (Fin.castAdd 12 (directionFin i d))).val z0) := by
      simp only [g,orbit_balance,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 0 := by rw [show (∑ k : Level, w k*(partialLevel k (Fin.castAdd 12 (directionFin i d))).val z0)=0
        from reduced_stationarity (directionFin i d),mul_zero]

end DiskCovering.N30.Lower.Candidate.Stress
