module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Lower.Candidate.StressData
public import DiskCovering.N30.Upper.Polynomial
meta import DiskCovering.N30.Lower.Candidate.StressData
meta import DiskCovering.N30.Upper.Polynomial

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Stress

open Upper DiskCovering.Exact.Interval
open scoped BigOperators

abbrev Contact := Fin 40

def contactIndex (e : Rod) : Contact :=
  if h : e.val < 72 then ⟨e.val/3, by omega⟩ else ⟨24+(e.val-72)/2, by omega⟩

def slot (e : Rod) : Nat := if e.val < 72 then e.val%3 else (e.val-72)%2

def sites (f : Contact) := attachment.getD f.val default

def vertex (f : Contact) (j : Nat) : Fin 30 :=
  let a := sites f
  if j = 0 then a.1 else if j = 1 then a.2.1 else a.2.2

theorem aligned : ∀ e : Rod, (rod e).1.val = (vertex (contactIndex e) (slot e)).val ∧
    (rod e).2.val = 30+(contactIndex e).val := by native_decide

def monomial (ks : List Root.Coord) : Formula :=
  ks.foldr (fun i a => (Formula.param i).times a) (.rat 1)

def diffTerm (m : Root.Monomial) : Formula :=
  let k := m.factors.count 15
  if k = 0 then .rat 0 else
    (Formula.rat ((m.coeff : ℚ)*(k : ℚ))).times (monomial (m.factors.erase 15))

def derivative (k : Fin 11) : Formula :=
  (Root.Inputs.polys (Fin.castAdd 16 k)).foldr (fun m s => (diffTerm m).plus s) (.rat 0)

def weightedDerivative (k : Fin 11) : Formula :=
  (Formula.param (Fin.natAdd 16 k)).times (derivative k)

def rEquation : Formula :=
  (List.finRange 11).foldr (fun k s => (weightedDerivative k).plus s) (.rat 1)

theorem rEquation_check : Polynomial.relation rEquation (.rat 1) 26 = true := by native_decide

theorem rEquation_zero : rEquation.val Root.exactRoot = 0 :=
  Polynomial.relation_sound Root.exactRoot_spec rEquation_check

def contactWeight (f : Contact) : Formula :=
  let k := orbit.getD f.val 0
  (Formula.rat (-(1/(multiplicity.getD k.val 0 : ℚ)))).times (weightedDerivative k)

def dotExpr (p q : PairExpr) : Formula := (p.1.times q.1).plus (p.2.times q.2)

def circumExpr (a b c : PairExpr) : PairExpr :=
  let u := subExpr b a
  let v := subExpr c a
  let uu := normExpr u
  let vv := normExpr v
  let d := ((Formula.rat 2).times (crossExpr u v)).recip
  (a.1.plus (((uu.times v.2).diff (vv.times u.2)).times d),
   a.2.plus (((u.1.times vv).diff (v.1.times uu)).times d))

def interiorBary (a b c : PairExpr) : Formula × Formula :=
  let w := circumExpr a b c
  let u := subExpr b a
  let v := subExpr c a
  let t := subExpr w a
  let d := (crossExpr u v).recip
  ((crossExpr t v).times d,(crossExpr u t).times d)

def boundaryBary (a b : PairExpr) : Formula :=
  let q := contactExpr a b
  let t := (q.2.minus,q.1)
  (dotExpr b t).minus.times ((dotExpr (subExpr a b) t).recip)

def fractions (f : Contact) : Formula × Formula × Formula :=
  let a := siteExpr (sites f).1
  let b := siteExpr (sites f).2.1
  if f.val < 24 then
    let (s,t) := interiorBary a b (siteExpr (sites f).2.2)
    (((Formula.rat 1).diff s).diff t,s,t)
  else
    let s := boundaryBary a b
    (s,(Formula.rat 1).diff s,.rat 0)

def selectedFraction (f : Contact) (j : Nat) : Formula :=
  let a := fractions f
  if j=0 then a.1 else if j=1 then a.2.1 else a.2.2

def rawWeight (e : Rod) : Formula :=
  (contactWeight (contactIndex e)).times (selectedFraction (contactIndex e) (slot e))

theorem fractions_sum (z : Root.VectorR) (f : Contact) :
    (fractions f).1.val z + (fractions f).2.1.val z + (fractions f).2.2.val z = 1 := by
  by_cases hf : f.val < 24
  · simp only [fractions, hf, ite_true, Formula.diff, Formula.val]
    push_cast
    ring
  · simp only [fractions, hf, ite_false, Formula.diff, Formula.val]
    push_cast
    ring

noncomputable def rootWeight (e : Rod) : ℝ := (rawWeight e).val Root.exactRoot

def proposal : Array Int := proposalCode.decode.getD #[]
theorem proposal_count : proposalCode.decode.isSome = true ∧ proposal.size = 1023 := by native_decide

def wBar (e : Rod) : ℚ := (proposal.getD e.val 0 : ℚ)/(2^80)

def wBox (e : Rod) : Bounds := ⟨wBar e-1/2^78, wBar e+1/2^78⟩

def wCheck (e : Rod) : Bool :=
  let expr := rawWeight e
  let b := expr.box
  let target := wBox e
  expr.safe && decide (0 < target.lo ∧ target.lo ≤ b.lo ∧ b.hi ≤ target.hi)

theorem all_weight_checks : ∀ e : Rod, wCheck e = true := by native_decide

theorem rootWeight_bound (e : Rod) : 0 < rootWeight e ∧ Contains (wBox e) (rootWeight e) := by
  have h := Bool.and_eq_true_iff.mp (all_weight_checks e)
  have hc : 0 < (wBox e).lo ∧ (wBox e).lo ≤ (rawWeight e).box.lo ∧
    (rawWeight e).box.hi ≤ (wBox e).hi := of_decide_eq_true h.2
  have hb := Formula.sound Root.exactRoot_spec (rawWeight e) h.1
  change Contains (rawWeight e).box (rootWeight e) at hb
  have hL : ((wBox e).lo : ℝ) ≤ ((rawWeight e).box.lo : ℝ) := by exact_mod_cast hc.2.1
  have hU : ((rawWeight e).box.hi : ℝ) ≤ ((wBox e).hi : ℝ) := by exact_mod_cast hc.2.2
  have hpos : (0 : ℝ) < ((wBox e).lo : ℝ) := by exact_mod_cast hc.1
  exact ⟨hpos.trans_le (hL.trans hb.1),hL.trans hb.1,hb.2.trans hU⟩

theorem rootWeight_error (e : Rod) : |rootWeight e-(wBar e : ℝ)| ≤ (1:ℝ)/2^78 := by
  have h := (rootWeight_bound e).2
  simp only [wBox,Contains,Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
    Rat.cast_ofNat] at h
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

end DiskCovering.N30.Lower.Candidate.Stress
