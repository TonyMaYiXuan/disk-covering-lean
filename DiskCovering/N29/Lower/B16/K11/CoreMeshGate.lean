module

public import DiskCovering.N29.Lower.B16.K11.CoreMeshBlocks.Block000
public import DiskCovering.N29.Lower.B16.K11.CoreMeshBlocks.Block001
meta import DiskCovering.N29.Lower.B16.K11.CoreMeshBlocks.Block000
meta import DiskCovering.N29.Lower.B16.K11.CoreMeshBlocks.Block001

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreMesh
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners)
private theorem paid (j : Role) : ok (role j)=true := by
  by_cases h0 : j.val < 32
  · exact CoreMeshBlocks.Classification.SixteenRingCore.Eleven.Annular.CoreMesh.Block000.paid j (by omega) h0
  exact CoreMeshBlocks.Classification.SixteenRingCore.Eleven.Annular.CoreMesh.Block001.paid j (by omega) j.isLt

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
private theorem assigned : ∀ s f,matchFace (source s) s f=true := by native_decide

noncomputable section
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
variable {n : Nat} {d : Fin n → Point} {m : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {v o : S → Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S} {w : S → Nat}

theorem physical (B : Attached D Q v rfl) (Z : Placed W w b a) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (identity : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) :
    shellArea Z.z ≤ (cost (source B.index):ℝ)*(Root.cap:ℝ)^2 ∧ ∀ j : Site,11≤j.val →
      shellArea Z.z ≤ ((13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.ObservedStar.amount B.index j:ℚ):ℝ)*(Root.cap:ℝ)^2 :=
  shell_bound B Z M cap identity _ (assigned B.index) (fun f => paid (key B.index f))

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreMesh
