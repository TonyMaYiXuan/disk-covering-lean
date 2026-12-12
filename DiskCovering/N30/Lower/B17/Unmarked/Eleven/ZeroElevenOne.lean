module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneBox.Zero11OneBox
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneBox.Zero11OneBox

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenOne
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Fin.NatCast

def rates:=Certificates.Eleven.Zero11OneCapRates.catalog
def ratesArr:=rates.toArray
def rateIndex:=book rates
def words11Aligned : List (Code 11 × Array Nat × List (Motion 11 × Nat)) :=
  (digits 11 17).map fun ds =>
    let w : Code 11 := digitCode ds
    (w, Array.ofFn (fun j : Fin 11 => advance w j + 1), alignments w)
def circuit (b : Model.ZeroBoxRows.Box):=decide (b.model<664) && Model.ZeroBoxRows.check 11 (core (b.model:Fin 664)) b

private def circuitFast (b : Model.ZeroBoxRows.Box) : Bool :=
  if b.model < 664 then Model.ZeroBoxRows.check 11 (coreArr.getD b.model []) b else false

private theorem circuitFast_eq (b : Model.ZeroBoxRows.Box) : circuitFast b = circuit b := by
  unfold circuitFast circuit
  by_cases h : b.model < 664
  · have hm : (b.model : Fin 664) = ⟨b.model, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
    rw [ite_eq_left h, decide_eq_true h, Bool.true_and, hm]
    have hg := coreArr_getD ⟨b.model, h⟩
    exact congrArg (fun c => Model.ZeroBoxRows.check 11 c b) hg
  · rw [ite_eq_right h, decide_eq_false h, Bool.false_and]

set_option maxRecDepth 200000 in
private theorem circuitsFast : Certificates.Eleven.OneBox.Zero11OneBox.rows.all circuitFast = true := by native_decide

private theorem circuits : Certificates.Eleven.OneBox.Zero11OneBox.rows.all circuit=true := by
  have h : circuitFast = circuit := funext circuitFast_eq
  rw [← h]
  exact circuitsFast

def scan (m : Fin 664):=
  let fs:=eleven m
  let tax:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.fee m
  if (shellCaps 11 fs).card=1 then
    (digits 11 17).all fun ds=>
      let w:Code 11:=digitCode ds
      if admissible m w then
        offer rates rateIndex fs w tax.1 tax.2 (capsList 11 fs) (alignments w) ||
        DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.accepted Certificates.Eleven.OneBox.Zero11OneBox.rows m.val (core m) w
      else true
  else true

def scanFast (m : Fin 664):=
  let fs:=eleven m
  let tax:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.fee m
  if (shellCaps 11 fs).card=1 then
    let cs:=capsList 11 fs
    let c:=core m
    let inner:=innerArr m
    let edges:=adjEdges m
    let mb:=DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.byModel Certificates.Eleven.OneBox.Zero11OneBox.rows m.val
    words11Aligned.all fun wa=>
      if admissibleFast inner edges wa.2.1 then
        (requests rateIndex cs wa.2.2).any (available ratesArr fs wa.1 tax.1 tax.2) ||
        mb.any (DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.admissible c wa.1)
      else true
  else true

private theorem scanFast_eq_scan (m : Fin 664) : scanFast m=scan m:=by
  have hadm : ∀ ds : List Nat,
      admissibleFast (innerArr m) (adjEdges m) (Array.ofFn (fun j : Fin 11 => advance (digitCode (k:=11) ds) j + 1)) =
      decide (admissible m (digitCode (k:=11) ds)) := fun ds =>
    admissibleFast_eq m (digitCode (k:=11) ds) rfl
  simp only [scanFast,scan,offer,ratesArr,words11Aligned,List.all_map,Function.comp_def,hadm,decide_eq_true_eq,
    DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.accepted]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem coveredFast : ∀m : Fin 664,scanFast m=true:=by native_decide

private theorem covered : ∀m : Fin 664,scan m=true:=fun m=>(scanFast_eq_scan m).symm.trans (coveredFast m)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb in
theorem excluded (S : Classification.OriginalShape.Shape M P) (none : ears D=0) (p : Whole.Eleven.ElevenCatalog.Placement)
    (lim : p.model.val<664) (place : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (d : Whole.Eleven.ElevenWord.DegreeRules p.model w) (l : ∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5)
    (bound : ∀i,Whole.Eleven.ElevenWord.advance w i≤2) (one : (shellCaps 11 (eleven ⟨p.model.val,lim⟩)).card=1) : False:=by
  let m:Fin 664:=⟨p.model.val,lim⟩
  let move:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.motion p
  let N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim place
  have well:admissible m (word w):=⟨d.lower,l,d.isolated⟩
  have h:=covered m
  rw [scan,ite_eq_left one] at h
  have aligned:=sync M P hk whole p w H
  have noMark:w.ear=Option.none:=by have hz:=H.flag;cases e:w.ear <;> simp_all
  obtain ⟨ds,inList,eq⟩:=Ten.ZeroTenMulti.words (word w) H.total noMark bound
  have row:=List.all_eq_true.mp h ds inList
  simp only [eq,ite_eq_left well] at row
  rcases Bool.or_eq_true_iff.mp row with short|box
  · obtain ⟨axis,r,hit,fit⟩:=offer_sound rates rateIndex (eleven m) (word w) _ _ short
    have paid:=DiskCovering.N30.Lower.B17.Unmarked.ZeroCapCatalog.eleven_paid (List.mem_append_left Certificates.Eleven.Zero11MultiCapRates.catalog hit)
    exact DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.physical M P hk hb whole (Or.inr rfl) hm S none
      (source_low M P hk two hm hb whole p w place H l) move N (eleven_atlas m) aligned axis r fit paid.1 paid.2
  · obtain ⟨b,hit,key,path⟩:=DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.accepted_sound _ _ _ _ box
    have checked:=(Bool.and_eq_true_iff.mp (List.all_eq_true.mp circuits b hit)).2
    have ix:(b.model:Fin 664)=m:=Fin.ext (by simp [key])
    rw [ix] at checked
    apply Model.ZeroBoxMesh.physical M P hk hb move (Whole.Eleven.ElevenCatalog.name M P hk two p ∘ DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.decode)
      hm none (typed m) (number M P hk two hm hb whole p lim place) N.shallow (word w)
      (Rings.RingMesh.mesh M P hk hb move whole aligned (by omega)) (core m) _ b checked path
    intro f hf
    exact DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.there (typed m) f (by rw [raw];exact hf)

end
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenOne
