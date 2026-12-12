module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroBarePhysical

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroAngleSource
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBareRows DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Leaves.K9.LeafNineTariff
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
variable {k : Nat} [NeZero k]

def annular (k : Nat) [NeZero k] (v : List Nat) :=
  let r:=u k v
  if chartOK k r then DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.possible (shape k r).edges else true

def central (k : Nat) [NeZero k] (v : List Nat) (F : List Triangle) (fs : Cells) :=
  if DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.Fits k v F fs then DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.possible (source k v F).edges else true

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=k) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hb in
theorem rim (hm : M.diagram.m=30) (no : ears D=0) {w : Code k} (p : Motion k)
    (sync : Synchronized M P hk p whole w) (s : Motion k) (v : List Nat)
    (same : ∀j,advance (code (u k v)) j=advance w (s.site j)) : annular k v=true:=by
  unfold annular;dsimp only
  split
  next good=>
    let sel:=DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.after p s
    have mesh:=DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.reframe M P hk hb whole p s sync hm no (u k v) same
    have all:RawCaps M P hk sel (u k v):=by intro t mem;simp [u] at mem
    exact DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.necessary D hb (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chart M P hk hb sel mesh good all) (Leaves.K9.LeafNineArea.original_radius M)
  next _=>rfl

include hb in
theorem disk (short : k≤13) {p : Motion k} {fs : Cells} {inside : Fin 13→Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p fs inside) {v : List Nat}
    (mesh : Mesh M P hk hb p (code (u k v))) (F : List Triangle) : central k v F fs=true:=by
  unfold central
  split
  next good=>exact DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.necessary D hb (DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N good mesh short) (Leaves.K9.LeafNineArea.original_radius M)
  next _=>rfl

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroAngleSource
