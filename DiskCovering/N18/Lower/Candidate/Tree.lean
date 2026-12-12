module

public import DiskCovering.N18.Lower.Candidate.DataLocal
public import DiskCovering.N18.Lower.Residual.CheckRuntime

@[expose] public section

namespace DiskCovering.N18.Lower.Candidate
open Root (thresholdU)
open Residual.Forest DiskCovering.N18.Lower.Exact.RationalBoxTree

inductive CandidateLeaf where
  | dual (force : RawForce)
  | anchorBall (certificate : ℕ)

structure CandidateRecord where
  graph : Graph 11
  matrix : QDBM 12
  root : QBox 12
  tree : ClosedTree 12 CandidateLeaf

def CandidateRecord.leafCheck (d : CandidateRecord) (b : QBox 12) : CandidateLeaf → Bool
  | .dual force => force.check d.graph b
  | .anchorBall i => decide (i < 62) && (Data.localCertificate i).check b

def CandidateRecord.check (d : CandidateRecord) : Bool :=
  d.graph.check &&
  decide (∀ i, d.root.lo i ≤ -d.matrix i 0 ∧ d.matrix 0 i ≤ d.root.hi i) &&
  d.tree.check d.matrix d.leafCheck d.root

/-- All 1219 nodes cover the original complete angular domain.  The force
leaves are impossible; every other leaf lies in the same-root anchor ball.
The only separate hypothesis is the explicitly stated local geometric
exclusion, which the isolation module must supply. -/
theorem CandidateRecord.excludes_of_local (d : CandidateRecord) (hc : d.check = true)
    {r : ℝ} (R : Realization d.graph r) (hr : r ≤ (thresholdU : ℝ))
    (hm : d.matrix.Contains R.theta)
    (hlocal : anchorDistance R.point ≤ (isolationRadius : ℝ)^2 → False) : False := by
  have hh : (d.graph.check = true ∧
      (∀ i, d.root.lo i ≤ -d.matrix i 0 ∧ d.matrix 0 i ≤ d.root.hi i)) ∧
      d.tree.check d.matrix d.leafCheck d.root = true := by
    simpa only [CandidateRecord.check,Bool.and_eq_true,decide_eq_true_eq] using hc
  have hb := DiskCovering.N18.Lower.Exact.RationalBoxTree.QDBM.box_contains_of_zero hm R.theta_zero hh.1.2
  apply d.tree.excludes_of_check d.matrix d.leafCheck (fun x => x = R.theta)
    _ d.root hh.2 R.theta rfl hm hb
  intro b l _ hl x hx hbox
  subst x
  cases l with
  | dual f => exact f.excludes d.graph b hl R hr hbox
  | anchorBall i =>
      have hi : i < 62 ∧ (Data.localCertificate i).check b = true := by
        simpa only [CandidateRecord.leafCheck,Bool.and_eq_true,decide_eq_true_eq] using hl
      have hball := (Data.localCertificate i).sound b hi.2 R.theta hbox
      apply hlocal
      simpa only [anchorDistance,R.anchors] using hball

end DiskCovering.N18.Lower.Candidate
