module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroBareStream
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Bare.Block662
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Bare.Block663
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroBareStream
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Bare.Block662
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Bare.Block663

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBare
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Rings.RingMesh
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def eligible (m : Fin 664) (ws : List Nat) :=
  let deg:=Whole.Eleven.ElevenWord.degree (native m) (originalWord (DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket.digitCode ws))
  decide ((∀i : Rim,4≤deg (.inl i)) ∧ ∃v,deg v≤5)
def words (m : Fin 664) := (DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket.digits 11 17).filter (eligible m)
def run (m : Fin 664) :=
  let fs:=eleven m;let tax:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.fee m
  if (shellCaps 11 fs).Nonempty then true else
  let bank:=if m.val=662 then Certificates.Eleven.Bare.Zero11Bare662.roles else Certificates.Eleven.Bare.Zero11Bare663.roles
  let ds:=if m.val=662 then Certificates.Eleven.Bare.Zero11Bare662.entries else Certificates.Eleven.Bare.Zero11Bare663.entries
  DiskCovering.N30.Lower.B17.Unmarked.ZeroBareStream.run (k:=11) fs (core m) tax.1 tax.2 bank.toArray (words m) ds

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem complete : ∀m : Fin 664,run m=true:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb in
theorem excluded (S : Classification.OriginalShape.Shape M P) (no : ears D=0) (p : Placement) (lim : p.model.val<664)
    (place : Placed (g M P hk two) p) (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (d : Whole.Eleven.ElevenWord.DegreeRules p.model w) (l : ∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5)
    (bound : ∀i,Whole.Eleven.ElevenWord.advance w i≤2) (bare : shellCaps 11 (eleven ⟨p.model.val,lim⟩)=∅) : False:=by
  let m:Fin 664:=⟨p.model.val,lim⟩
  have N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim place
  have sync:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.sync M P hk whole p w H
  have noMark:w.ear=Option.none:=by have h:=H.flag;cases e:w.ear <;> simp_all
  obtain ⟨v,mem,eq⟩:=Ten.ZeroTenMulti.words (word w) H.total noMark bound
  have valid:v∈words m:=by
    apply List.mem_filter.mpr
    refine ⟨mem,?_⟩
    unfold eligible;rw [eq]
    exact decide_eq_true ⟨fun i=>d.lower (.inl i),l⟩
  have empty:¬(shellCaps 11 (eleven m)).Nonempty:=by change shellCaps 11 (eleven m)=∅ at bare;simp [bare]
  have pay:=complete m
  rw [run,ite_eq_right empty] at pay
  obtain ⟨chart,role,diag,check⟩:=DiskCovering.N30.Lower.B17.Unmarked.ZeroBareStream.brings _ _ _ _ _ pay valid
  let motion:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.motion p
  have mesh:=Rings.RingMesh.mesh M P hk hb motion whole sync (by omega)
  have same:DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code (k:=11) (Model.ZeroBareRows.u 11 v)=word w:=eq
  apply DiskCovering.N30.Lower.B17.Unmarked.ZeroBarePhysical.excluded M P hk hb motion N chart (same.symm ▸ mesh) (by decide) (Or.inr rfl) hm whole S no
    (source_low M P hk two hm hb whole p w place H l) (eleven_atlas m) role diag check

include hm hb in
/-- Every actual unmarked eleven-shell chart uses a three-step shell. -/
theorem three (S : Classification.OriginalShape.Shape M P) (no : ears D=0) (p : Placement) (lim : p.model.val<664)
    (place : Placed (g M P hk two) p) (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (d : Whole.Eleven.ElevenWord.DegreeRules p.model w) (l : ∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5) :
    ∃i : Rim,Whole.Eleven.ElevenWord.advance w i=3:=by
  by_contra missing
  have narrow (i : Rim) : Whole.Eleven.ElevenWord.advance w i≤2:=by
    have hi:=(w.step i).isLt
    have absent:Whole.Eleven.ElevenWord.advance w i≠3:=fun h=>missing ⟨i,h⟩
    change (w.step i).val≠3 at absent
    change (w.step i).val≤2
    omega
  by_cases caps:(shellCaps 11 (eleven ⟨p.model.val,lim⟩)).Nonempty
  · exact DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenCaps.excluded M P hk two hm hb whole S no p lim place w H d l narrow caps
  · exact excluded M P hk two hm hb whole S no p lim place w H d l narrow (Finset.not_nonempty_iff_eq_empty.mp caps)

include hk hm hb in
theorem original (S : Classification.OriginalShape.Shape M P) (no : ears D=0) :
    ∃(a : Fin P.size) (b : Fin P.size),B18.Planar.B18Actual.RunGeometry.steps M (rebase P a) whole b=3:=by
  obtain ⟨two,a,p,w,lim,place,H,mesh,d,l,_⟩:=Whole.Eleven.ElevenOriginalSource.physical M P hk hm hb whole S
  obtain ⟨i,eq⟩:=three M (rebase P a) hk two hm hb whole (DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.shape M P S a) no p lim place w H d l
  exact ⟨a,Whole.Eleven.ElevenWord.receiver hk p i,(H.steps i).symm.trans eq⟩

end
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBare
