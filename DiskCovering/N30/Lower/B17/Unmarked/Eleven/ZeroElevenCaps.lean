module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenOne
public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutWords

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenCaps
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb in
theorem excluded (S : Classification.OriginalShape.Shape M P) (no : ears D=0) (p : Placement) (lim : p.model.val<664)
    (place : Placed (g M P hk two) p) (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (d : Whole.Eleven.ElevenWord.DegreeRules p.model w) (l : ∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5)
    (bound : ∀i,Whole.Eleven.ElevenWord.advance w i≤2) (caps : (shellCaps 11 (eleven ⟨p.model.val,lim⟩)).Nonempty) : False:=by
  let m:Fin 664:=⟨p.model.val,lim⟩
  by_cases one:(shellCaps 11 (eleven m)).card=1
  · exact DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenOne.excluded M P hk two hm hb whole S no p lim place w H d l bound one
  have many:2≤(shellCaps 11 (eleven m)).card:=by
    change (shellCaps 11 (eleven m)).Nonempty at caps
    have h:=Finset.card_pos.mpr caps;omega
  obtain ⟨s,bad⟩:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenMulti.necessary M P hk two hm hb whole S no p lim place w H d l bound many
  let frame:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.motion p
  have N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim place
  have sync:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.sync M P hk whole p w H
  rcases bad with ⟨tri,sum⟩|⟨ch,sum⟩
  · let t:Cell:={s.val,(s+1).val,(s+2).val}
    have mem:t∈eleven m:=(Finset.mem_filter.mp tri).1
    apply Model.ZeroCutWords.impossible M P hk whole hm hb no frame N sync bound s false
      (by simpa only [Model.ZeroCutWords.total,Bool.false_eq_true,ite_false,add_zero] using sum) t mem (by simp [t])
    simp [t,Model.ZeroCutWords.width]
  · obtain ⟨t,tc,atS,atT⟩:=ch
    have mem:t∈eleven m:=(Finset.mem_filter.mp tc).1
    apply Model.ZeroCutWords.impossible M P hk whole hm hb no frame N sync bound s true
      (by simpa only [Model.ZeroCutWords.total,ite_true] using sum) t mem atS
    simpa only [Model.ZeroCutWords.width,ite_true,Nat.cast_ofNat] using atT

end
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenCaps
