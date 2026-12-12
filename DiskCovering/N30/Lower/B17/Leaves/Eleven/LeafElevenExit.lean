module

public import DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEndpoint
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.LeafStarCatalog
meta import DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEndpoint
meta import DiskCovering.N30.Lower.Classification.UnifiedKernels.LeafStarCatalog

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafElevenExit
open Root (radius)

open DiskCovering.N30.Lower.Classification Classification.TwoFanFootprints DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N30.Lower.B17.OneDeep OneDeep.Eleven

def rates : List DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafJoint.Fee := (List.finRange 348).map Classification.UnifiedKernels.LeafStarCatalog.keyPrice

attribute [irreducible] rates

def check (k : ℕ) :=
  DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafJoint.check rates k (DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEndpoint.cap k) 26 (OneDeep.Eleven.Scalar.Q-1) OneDeep.Eleven.Scalar.Q
    (OneDeep.Eleven.Scalar.Q-3) (2+Classification.UnifiedKernels.StarPackets.E)

set_option maxRecDepth 100000 in
theorem single_checked : check 1 = true := by native_decide

set_option maxRecDepth 100000 in
theorem double_checked : check 2 = true := by native_decide

set_option maxRecDepth 100000 in
theorem triple_checked : check 3 = true := by native_decide

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem sources {z : Fin M.diagram.m} (single : deepSites M.diagram.center = {z})
    (j : Fin P.size) (r : DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafJoint.Fee) (member : r ∈ rates)
    (low : (DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafJoint.shellFloor r:ℝ) ≤ rad M P j) : sourceBill M P z j ≤ (r.2:ℝ) := by
  unfold rates at member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  let s := Classification.UnifiedKernels.LeafStarCatalog.atSlot i
  have eq := Classification.UnifiedKernels.LeafStarCatalog.atSlot_keyPrice i
  have kt : s.tick = (Classification.UnifiedKernels.LeafStarCatalog.keyPrice i).1 := congrArg Prod.fst eq
  have fee : s.limit = (Classification.UnifiedKernels.LeafStarCatalog.keyPrice i).2 := congrArg Prod.snd eq
  have nonneg : 0 ≤ s.limit := fee.symm ▸ Classification.UnifiedKernels.LeafStarCatalog.price_nonneg i
  have radius : (s.radius:ℝ) ≤ rad M P j := by
    simpa only [Classification.UnifiedKernels.StarPackets.Source.radius,DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafJoint.shellFloor,kt] using low
  have value := DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafJoint.source_price M P single j s (Classification.UnifiedKernels.LeafStarCatalog.atSlot_checked i) nonneg radius
  rwa [fee] at value

/-- Eleven shell sites and one original attachment exhaust seventeen owners and the single deep site. -/
theorem excluded (hm : M.diagram.m = 30) (hb : M.diagram.B = 17) (hk : P.size = 11)
    (S : Classification.OriginalShape.Shape M P) (leaf : (Classification.ShortCaps.annex M).card = 1) : False := by
  have count := S.total
  obtain ⟨z,single⟩ := Finset.card_eq_one.mp
    (show (deepSites M.diagram.center).card = 1 by omega)
  obtain ⟨x,attached⟩ := Finset.card_eq_one.mp leaf
  apply DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven.impossible_of_endpoint_prices M P hb hk S.turn single attached
  have accepted : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → check k = true := by
    intro k small upper
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact single_checked
    · exact double_checked
    · exact triple_checked
  exact fun i j hj => DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEndpoint.paid M P rates hb hk S.turn single
    (sources M P single) accepted i j hj

end DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafElevenExit
