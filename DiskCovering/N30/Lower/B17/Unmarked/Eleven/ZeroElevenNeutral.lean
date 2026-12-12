module

public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenTips
public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenRoles

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNeutral
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def suitable (v : List Nat) (base collar : ℚ) (a : Offer) : Prop :=
  a.rate.widths=v ∧ a.rate.caps=[] ∧ (a.rate.baseTax:ℚ)/10000≤base ∧
    (a.rate.collarTax:ℚ)/10000≤collar
instance (v : List Nat) (q b : ℚ) (a : Offer) : Decidable (suitable v q b a):=by
  unfold suitable;infer_instance

def ratesArr : Array Offer := Three.ZeroThreeElevenTips.rates.toArray

/-- A price with no central face requirement can be read once for an entire receiver orbit. -/
def available (base collar : ℚ) (v : List Nat) :=
  (Three.ZeroThreeElevenTips.index.getD (DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket.signature v,[]) []).any (fun j=>
    ratesArr[j]?.any fun a=>decide (suitable v base collar a))

theorem source {q b : ℚ} {v : List Nat} (hit : available q b v=true) :
    ∃a∈Three.ZeroThreeElevenTips.rates,suitable v q b a:=by
  obtain ⟨j,_,yes⟩:=List.any_eq_true.mp hit
  cases slot:ratesArr[j]? with
  | none=>simp [slot] at yes
  | some a=>
    have member:Three.ZeroThreeElevenTips.rates[j]?=some a:=by simpa [ratesArr] using slot
    exact ⟨a,List.mem_of_getElem? member,of_decide_eq_true (by simpa [slot] using yes)⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)

include hm hb in
theorem physical (S : Classification.OriginalShape.Shape M P) (none : ears M.diagram=0)
    (p : Whole.Eleven.ElevenCatalog.Placement) (lim : p.model.val<664)
    (placed : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (low : ∃j,Whole.Eleven.ElevenWord.degree p.model w j≤5) :
    let tax:=fee ⟨p.model.val,lim⟩
    available tax.1 tax.2 (Three.ZeroThreeElevenRoles.first (word w))=false:=by
  let m:Fin 664:=⟨p.model.val,lim⟩
  let s:=Three.ZeroThreeElevenRoles.orientation (word w)
  cases paid:available (fee m).1 (fee m).2 (Three.ZeroThreeElevenRoles.first (word w)) with
  | false=>exact paid
  | true=>
    obtain ⟨a,mem,width,empty,base,collar⟩:=source paid
    have fits:DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.fits (eleven m) (word w) s a.rate:=by
      refine ⟨?_,by simp [empty],base,collar⟩
      intro j
      simpa only [DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code,Model.ZeroBareRows.u,width,Three.ZeroThreeElevenRoles.first,s] using
        Three.ZeroThreeWords.readWord (word w) s j
    exact False.elim (DiskCovering.N30.Lower.B17.Unmarked.ZeroTipPhysical.excluded M P hk hb whole hm S none
      (source_low M P hk two hm hb whole p w placed H low) (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.motion p)
      (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim placed) (eleven_atlas m)
      (DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.sync M P hk whole p w H) s a fits (List.all_eq_true.mp Certificates.Eleven.ThreeTips.Zero11ThreeTips.verified a mem))

end
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNeutral
