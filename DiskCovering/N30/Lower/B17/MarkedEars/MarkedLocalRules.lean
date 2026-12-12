module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedIncidence
meta import DiskCovering.N30.Lower.B17.MarkedEars.MarkedIncidence

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedLocalRules
open Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenGraph Unmarked.Model.ZeroCutWords

/-- The receiver count in a cap excludes the additional boundary step of a two-step port. -/
def agrees (v:Whole.Eleven.ElevenWord.Code) (e s:Rim) (q:Bool):Bool:=
  let n:=total (Whole.Eleven.ElevenWord.widthAt v) s q
  let middle:=Whole.Eleven.ElevenWord.widthAt v (s+1)+Whole.Eleven.ElevenWord.widthAt v (s+2)
  if q then decide (2≤n ∧ n≤4 ∧ e∈sites s q ∧ 2≤middle)
  else decide (n≤6 ∧ (e∈sites s q → n≤4))

private theorem one_fee:∀(s e:Rim) (q:Bool),
    total (fun j=>if j=e then 1 else 0) s q=(if e∈sites s q then 1 else 0):=by native_decide

theorem total_steps (v:Whole.Eleven.ElevenWord.Code) (e s:Rim) (b:Fin 3) (q:Bool) (ear:v.ear=some (e,b))
    (room:1≤Whole.Eleven.ElevenWord.advance v e):total (Whole.Eleven.ElevenWord.advance v) s q=
      total (Whole.Eleven.ElevenWord.widthAt v) s q+(if e∈sites s q then 1 else 0):=by
  have fix (j:Rim):Whole.Eleven.ElevenWord.advance v j=Whole.Eleven.ElevenWord.widthAt v j+(if j=e then 1 else 0):=by
    by_cases t:j=e
    · subst j;simp only [Whole.Eleven.ElevenWord.widthAt,Whole.Eleven.ElevenWord.fee,ear,ite_true];omega
    · simp [Whole.Eleven.ElevenWord.widthAt,Whole.Eleven.ElevenWord.fee,ear,t]
  rw [←one_fee s e q]
  have a0:=fix s;have a1:=fix (s+1);have a2:=fix (s+2);have a3:=fix (s+3)
  cases q <;> simp [total] <;> omega

theorem local_cap (v:Whole.Eleven.ElevenWord.Code) (e s:Rim) (b:Fin 3) (q:Bool)
    (ear:v.ear=some (e,b)) (room:1≤Whole.Eleven.ElevenWord.advance v e)
    (old:Unmarked.ZeroMarkedCut.tooWide (Unmarked.Eleven.ZeroElevenBase.word v) s q=false)
    (more:Ears.Caps.EarCapCases.clash (Unmarked.Eleven.ZeroElevenBase.word v) s q=false)
    (privateWidth:q=true → 2≤Whole.Eleven.ElevenWord.widthAt v (s+1)+Whole.Eleven.ElevenWord.widthAt v (s+2)):
    agrees v e s q=true:=by
  have eq:=total_steps v e s b q ear room
  have particular:(Unmarked.Eleven.ZeroElevenBase.word v).ear=some (e,b):=ear
  have same:Rings.RingMesh.advance (Unmarked.Eleven.ZeroElevenBase.word v)=Whole.Eleven.ElevenWord.advance v:=rfl
  have paid:Whole.Eleven.ElevenWord.widthAt v (s+1)+Whole.Eleven.ElevenWord.widthAt v (s+2)≤total (Whole.Eleven.ElevenWord.widthAt v) s true:=by
    simp [total]; omega
  simp only [Unmarked.ZeroMarkedCut.tooWide,Ears.Caps.EarCapCases.clash,particular,same] at old more
  by_cases loc:e∈sites s q <;> cases q <;>
    simp [agrees,loc] at old more eq privateWidth ⊢ <;> omega

def mandatory (m:Fin 664) (v:Whole.Eleven.ElevenWord.Code):Bool:=
  match v.ear with
  | none=>false
  | some (e,_)=> (chords (Unmarked.ZeroTaxAtlas.eleven m)).all (fun (s,q)=>agrees v e s q)

theorem from_rules (m:Fin 664) (v:Whole.Eleven.ElevenWord.Code) (e:Rim) (t:Fin 3)
    (ear:v.ear=some (e,t)) (room:1≤Whole.Eleven.ElevenWord.advance v e)
    (rules:Whole.Eleven.ElevenWord.DegreeRules (Unmarked.Eleven.ZeroElevenBase.native m) v)
    (old:Unmarked.ZeroMarkedCut.rejected (Unmarked.ZeroTaxAtlas.eleven m) (Unmarked.Eleven.ZeroElevenBase.word v)=false)
    (more:Ears.Caps.EarCapCases.rejected (Unmarked.ZeroTaxAtlas.eleven m) (Unmarked.Eleven.ZeroElevenBase.word v)=false):mandatory m v=true:=by
  simp only [mandatory,ear,List.all_eq_true]
  rintro ⟨s,q⟩ member
  apply local_cap v e s t q ear room
  · cases h:Unmarked.ZeroMarkedCut.tooWide (Unmarked.Eleven.ZeroElevenBase.word v) s q with
    | false=>rfl
    | true=>exact False.elim (Bool.noConfusion (old.symm.trans (List.any_eq_true.mpr ⟨(s,q),member,h⟩)))
  · cases h:Ears.Caps.EarCapCases.clash (Unmarked.Eleven.ZeroElevenBase.word v) s q with
    | false=>rfl
    | true=>exact False.elim (Bool.noConfusion (more.symm.trans (List.any_eq_true.mpr ⟨(s,q),member,h⟩)))
  · rintro rfl
    exact DiskCovering.N30.Lower.B17.MarkedEars.MarkedIncidence.two_private m v rules s member

noncomputable section
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root)) (hk:P.size=11)
variable (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (whole:originalBlock M.root=Q M.diagram)
local notation "D"=>M.diagram

theorem original (hm:M.diagram.m=30) (hb:M.diagram.B=17) (one:ears D=1) (p:Placement) (lim:p.model.val<664)
    (placed:Placed (g M P hk two) p) (q:Rings.RingMesh.Motion 11) (w:Rings.RingMesh.Code 11)
    (H:Rings.RingMesh.Synchronized M P hk q whole w) (mark:w.ear=some (0,0)):
    mandatory ⟨p.model.val,lim⟩ (Center.MarkedCenterWord.read (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative (Unmarked.ZeroTaxOriginal.motion p) q) w)=true:=by
  let m:Fin 664:=⟨p.model.val,lim⟩;let u:=Unmarked.ZeroTaxOriginal.motion p;let d:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative u q
  let v:=Center.MarkedCenterWord.read d w
  have id:Unmarked.Eleven.ZeroElevenBase.native m=p.model:=Fin.ext rfl
  have V:=Center.MarkedCenterWord.original M P hk p whole hm hb one q w H mark
  have atEar:v.ear=some (d.site 0,Center.MarkedCenterWord.tip d w):=rfl
  have least:=(V.location _ _ atEar).1
  have Z:=Unmarked.Eleven.ZeroElevenBase.sync M P hk whole p v V
  let N:=Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim placed
  exact from_rules m v (d.site 0) (Center.MarkedCenterWord.tip d w) atEar
    (by change (Center.MarkedCenterWord.tip d w).val+2≤Whole.Eleven.ElevenWord.advance v (d.site 0) at least;omega)
    (id.symm ▸ Whole.Eleven.ElevenWord.degree_rules M P hk two p whole hm hb placed v V)
    (Unmarked.ZeroMarkedCut.physical M P hk whole hm hb one u N Z) (Ears.Caps.EarCapCases.physical M P hk whole hm hb one u N Z)

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedLocalRules
