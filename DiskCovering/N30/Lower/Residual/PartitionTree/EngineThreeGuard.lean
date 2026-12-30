module

public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.SkelBank00
public import DiskCovering.N30.Lower.Residual.PartitionTree.EngineExclusion
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.SkelBank00
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign
meta import DiskCovering.N30.Lower.Residual.PartitionTree.EngineExclusion

/-!
Discharges `PartitionTree.EngineExclusion.K3Engine3DPFixedHyp` unconditionally
via `native_decide` using the Engine-3 `earCarryG` transition in `NativeKernel`.
-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.EngineThreeGuard

open DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves
open DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign (checkDPEng3FixedBundles)
open DiskCovering.N30.Lower.Residual.PartitionTree.EngineExclusion (K3Engine3DPFixedHyp)

@[expose] public section

theorem checkDPEng3FixedBundles_skelBank_ok :
    (match SkelBank00.skel_bank_2054.decode with
     | some sd => checkDPEng3FixedBundles sd
     | none => false) = true := by
  native_decide

theorem k3Engine3DPFixed_ok : K3Engine3DPFixedHyp := by
  intro sd hSd
  have h := checkDPEng3FixedBundles_skelBank_ok
  rw [hSd] at h
  exact h

end

end DiskCovering.N30.Lower.Residual.PartitionTree.EngineThreeGuard
