module

public import DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafJoint

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEndpoint
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N30.Lower.Classification Classification.PhysicalRim Classification.TwoFanFootprints DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.N30.Lower.B17.OneDeep OneDeep.Eleven
open scoped BigOperators Classical

def cap (k : ℕ) : ℚ := if k = 1 then 16623/10000 else if k = 2 then 13502/10000 else 12606/10000

theorem active_eq (k : ℕ) : (cap k:ℝ) = DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven.activeRate k := by
  by_cases one : k = 1 <;> by_cases two : k = 2 <;> norm_num [cap,DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven.activeRate,one,two]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- A validated bank and three two-dimensional checks bound both endpoints of every original SSO rod. -/
theorem paid (rows : List DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafJoint.Fee) (hb : M.diagram.B = 17) (hk : P.size = 11)
    (winding : (∑ i, DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i))) = 1)
    {z : Fin M.diagram.m} (single : deepSites M.diagram.center = {z})
    (sources : ∀ j r, r ∈ rows → (DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafJoint.shellFloor r:ℝ) ≤ rad M P j →
      sourceBill M P z j ≤ (r.2:ℝ))
    (accepted : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafJoint.check rows k (cap k) 26
      (OneDeep.Eleven.Scalar.Q-1) OneDeep.Eleven.Scalar.Q (OneDeep.Eleven.Scalar.Q-3) (2+Classification.UnifiedKernels.StarPackets.E) = true)
    (i j : Fin P.size) (atEnd : j = i ∨ j = finRotate P.size i) :
    edgeBill M P z i j ≤ DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven.activeRate (h M P (owner M.diagram P i)) := by
  let D := M.diagram
  let o := owner D P i
  let k := h M P o
  have present : i ∈ B16.OneDeep.edges D P o := by simp [B16.OneDeep.edges,o]
  have positive : 1 ≤ k := Finset.card_pos.mpr ⟨i,present⟩
  have bound := OneDeep.MixedRim.off_owner M P hb (by omega) winding o
  change k+8 ≤ P.size at bound
  have small : k ≤ 3 := by omega
  by_cases far : 2+E ≤ rad M P j
  · have rates := DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven.distant_prices M P single i j atEnd far
    have choices : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    change edgeBill M P z i j ≤ DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven.activeRate k
    rcases choices with one | two | three
    · have pay := rates.1 one
      rw [one]
      norm_num [DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven.activeRate]; linarith only [pay]
    · have pay := rates.2.1 two
      rw [two]
      norm_num [DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven.activeRate]; linarith only [pay]
    · have pay := rates.2.2 three
      rw [three]
      norm_num [DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven.activeRate]; linarith only [pay]
  · have ob := owner_range M o
    have name : length (scaledSite D (D.boundary.owner o)) = outer M P i :=
      congrArg (fun t => length (scaledSite D t)) (owner_id D P i)
    rw [name] at ob
    have tb := DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven.shell_range M P j
    have op : 0 < outer M P i :=
      lt_of_lt_of_le (by norm_num [OneDeep.Eleven.Scalar.Q] : (0:ℝ) < ((OneDeep.Eleven.Scalar.Q-1:ℚ):ℝ)) ob.1
    have tp : 0 < rad M P j :=
      lt_of_lt_of_le (by norm_num [OneDeep.Eleven.Scalar.Q] : (0:ℝ) < ((OneDeep.Eleven.Scalar.Q-3:ℚ):ℝ)) tb.1
    have nearBox : rad M P j ≤ ((2+Classification.UnifiedKernels.StarPackets.E:ℚ):ℝ) := by
      have near := (lt_of_not_ge far).le
      simpa [Classification.UnifiedKernels.StarPackets.E,E] using near
    have paid := DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafJoint.sound op tp (DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven.endpoint_rod M P i j atEnd)
      (sources j) 26 ob ⟨tb.1,nearBox⟩ (accepted k positive small)
    rw [OneDeep.Eleven.Scalar.amount_rings] at paid
    have arc := actual_arc M o
    rw [name] at arc
    have ownerCost : ownerBill M o ≤ OneDeep.Eleven.Scalar.amount OneDeep.Eleven.Scalar.outerRings (outer M P i) := by
      rw [OneDeep.Eleven.Scalar.amount_outer]
      unfold ownerBill sitePhi
      rw [name]
      exact add_le_add (mul_le_mul_of_nonneg_left arc (by norm_num [outerWeight] : (0:ℝ) ≤ outerWeight)) le_rfl
    have divided := div_le_div_of_nonneg_right ownerCost (show (0:ℝ) ≤ k by positivity)
    have same : ((k:ℚ):ℝ) = (k:ℝ) := by norm_cast
    have w : (DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafJoint.weightQ:ℝ) = starWeight := by norm_num [DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafJoint.weightQ,starWeight]
    simp only [same,w,active_eq] at paid
    change endpointFee (outer M P i) (rad M P j) +
      (phi (rad M P j) + starWeight*sourceBill M P z j) + ownerBill M o/(k:ℝ) ≤ DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven.activeRate k
    linarith only [paid,divided]

end DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEndpoint
