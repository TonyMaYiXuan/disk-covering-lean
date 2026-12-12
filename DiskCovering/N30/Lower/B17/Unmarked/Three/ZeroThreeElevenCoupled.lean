module

public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenPairs
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupled
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupled

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenCoupled
open DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket Rings.RingMesh Eleven.ZeroElevenBase DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def index:=book Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupled.rows
def attempted:=DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenPairs.request Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupled.rows index
def rowsArr := Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupled.rows.toArray
def attemptedFast := DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenPairs.requestArr rowsArr index

@[csimp] theorem attempted_eq_fast : attempted = attemptedFast := by
  funext m w
  exact DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenPairs.request_eq_arr
    Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupled.rows index m w
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)

include hm hb in
theorem physical (S : Classification.OriginalShape.Shape M P) (no : ears M.diagram=0) (p : Whole.Eleven.ElevenCatalog.Placement)
    (lim : p.model.val<664) (place : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (l : ∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5) : attempted ⟨p.model.val,lim⟩ (word w)=false:=by
  exact DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenPairs.forbid M P hk two hm hb whole _ _ Certificates.Eleven.ThreeCoupled.Zero11ThreeCoupled.verified S no p lim place w H l

end
end DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenCoupled
