module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTipPhysical
public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenFront
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenTips
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Eleven.ZeroElevenBase
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def rates:=Certificates.Eleven.ThreeTips.Zero11ThreeTips.rows
def catalog:=rates.map ZeroTipRows.Offer.rate
def index:=book catalog
def attempted (m : Fin 664) (w : Code 11) :=
  let tax:=fee m
  offer catalog index (eleven m) w tax.1 tax.2 (capsList 11 (eleven m)) (alignments w)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)

include hm hb in
theorem physical (S : Classification.OriginalShape.Shape M P) (no : ears M.diagram=0) (p : Whole.Eleven.ElevenCatalog.Placement)
    (lim : p.model.val<664) (place : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (l : ∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5) : attempted ⟨p.model.val,lim⟩ (word w)=false:=by
  let m:Fin 664:=⟨p.model.val,lim⟩
  cases paid:attempted m (word w) with
  | false=>rfl
  | true=>
    obtain ⟨s,r,mem,fit⟩:=offer_sound catalog index (eleven m) (word w) _ _ paid
    obtain ⟨a,ax,eq⟩:=List.mem_map.mp mem
    subst r
    have ok:=List.all_eq_true.mp Certificates.Eleven.ThreeTips.Zero11ThreeTips.verified a ax
    exact False.elim (DiskCovering.N30.Lower.B17.Unmarked.ZeroTipPhysical.excluded M P hk hb whole hm S no
      (source_low M P hk two hm hb whole p w place H l) (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.motion p)
      (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim place)
      (eleven_atlas m) (sync M P hk whole p w H) s a fit ok)

end
end DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenTips
