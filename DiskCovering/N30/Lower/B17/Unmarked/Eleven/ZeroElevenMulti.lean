module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.MultiBox.Zero11MultiBox
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.MultiChecks.Part00
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.MultiChecks.Part01
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.MultiChecks.Part02
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.MultiChecks.Part03
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.MultiBox.Zero11MultiBox
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.MultiChecks.Part00
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.MultiChecks.Part01
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.MultiChecks.Part02
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.MultiChecks.Part03

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenMulti
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Fin.NatCast

def rates:=DiskCovering.N30.Lower.B17.Unmarked.ZeroCapCatalog.eleven
def ratesArr:=rates.toArray
def rateIndex:=book rates
def words11Aligned : List (Code 11 × List (Motion 11 × Nat)) :=
  (digits 11 17).map fun ds => let w : Code 11 := digitCode ds; (w, alignments w)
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
private theorem circuitsFast : Certificates.Eleven.MultiBox.Zero11MultiBox.rows.all circuitFast = true := by native_decide

private theorem circuits : Certificates.Eleven.MultiBox.Zero11MultiBox.rows.all circuit=true := by
  have h : circuitFast = circuit := funext circuitFast_eq
  rw [← h]
  exact circuitsFast

def single (cs : Cells) (i : Fin 11) : Prop:={i.val,(i+1).val,(i+2).val}∈cs
def double (cs : Cells) (i : Fin 11) : Prop:=∃f∈cs,i.val∈f ∧ (i+3).val∈f
instance (cs : Cells) (i : Fin 11) : Decidable (single cs i):=by unfold single;infer_instance
instance (cs : Cells) (i : Fin 11) : Decidable (double cs i):=by unfold double;infer_instance

def long (m : Fin 664) (w : Code 11) : Prop:=
  let cs:=shellCaps 11 (eleven m)
  ∃i : Fin 11,let a:=advance w i;let b:=advance w (i+1);let c:=advance w (i+2);let d:=advance w (i+3)
    (single cs i ∧ 6≤a+b+c) ∨ (double cs i ∧ 6≤a+b+c+d)
instance (m : Fin 664) (w : Code 11) : Decidable (long m w):=by unfold long;infer_instance

def scan (m : Fin 664):=
  let fs:=eleven m
  let tax:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.fee m
  if 2≤(shellCaps 11 fs).card then
    (digits 11 17).all fun ds=>
      let w:Code 11:=digitCode ds
      if admissible m w then
        offer rates rateIndex fs w tax.1 tax.2 (capsList 11 fs) (alignments w) ||
        (decide (long m w) || DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.accepted Certificates.Eleven.MultiBox.Zero11MultiBox.rows m.val (core m) w)
      else true
  else true

private theorem scanFast_eq_scan (m : Fin 664) : MultiChecks.ZeroElevenMultiFast.scanFast m = scan m := by
  have hlong : ∀ w, MultiChecks.ZeroElevenMultiFast.longAtFast
      (MultiChecks.ZeroElevenMultiFast.singleMask (shellCaps 11 (eleven m)))
      (MultiChecks.ZeroElevenMultiFast.doubleMask (shellCaps 11 (eleven m))) w = decide (long m w) := fun w => by
    rw [MultiChecks.ZeroElevenMultiFast.longAtFast_eq]
    apply decide_eq_decide.mpr; rfl
  have hadm : ∀ ds : List Nat,
      admissibleFast (innerArr m) (adjEdges m) (Array.ofFn (fun j : Fin 11 => advance (digitCode (k:=11) ds) j + 1)) =
      decide (admissible m (digitCode (k:=11) ds)) := fun ds =>
    admissibleFast_eq m (digitCode (k:=11) ds) rfl
  simp only [MultiChecks.ZeroElevenMultiFast.scanFast, scan, offer, MultiChecks.ZeroElevenMultiFast.ratesArr, MultiChecks.ZeroElevenMultiFast.rates,
    MultiChecks.ZeroElevenMultiFast.rateIndex, MultiChecks.ZeroElevenMultiFast.words11Aligned, rates, rateIndex, List.all_map, Function.comp_def,
    hlong, hadm, decide_eq_true_eq, DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.accepted]

private theorem coveredFast : ∀ m : Fin 664, MultiChecks.ZeroElevenMultiFast.scanFast m = true := by
  intro m
  by_cases h0 : m.val < 166
  · simpa using MultiChecks.ZeroElevenMultiS0.shard ⟨m.val, h0⟩
  · by_cases h1 : m.val < 332
    · convert MultiChecks.ZeroElevenMultiS1.shard ⟨m.val - 166, by omega⟩ using 2; ext; dsimp; omega
    · by_cases h2 : m.val < 498
      · convert MultiChecks.ZeroElevenMultiS2.shard ⟨m.val - 332, by omega⟩ using 2; ext; dsimp; omega
      · convert MultiChecks.ZeroElevenMultiS3.shard ⟨m.val - 498, by omega⟩ using 2; ext; dsimp; omega

private theorem covered : ∀ m : Fin 664, scan m = true := fun m => (scanFast_eq_scan m).symm.trans (coveredFast m)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb in
theorem necessary (S : Classification.OriginalShape.Shape M P) (none : ears D=0) (p : Whole.Eleven.ElevenCatalog.Placement)
    (lim : p.model.val<664) (place : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (d : Whole.Eleven.ElevenWord.DegreeRules p.model w) (l : ∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5)
    (bound : ∀i,Whole.Eleven.ElevenWord.advance w i≤2) (many : 2≤(shellCaps 11 (eleven ⟨p.model.val,lim⟩)).card)
     : long ⟨p.model.val,lim⟩ (word w):=by
  by_contra cut
  let m:Fin 664:=⟨p.model.val,lim⟩
  let move:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.motion p
  let N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim place
  have well:admissible m (word w):=⟨d.lower,l,d.isolated⟩
  have h:=covered m
  rw [scan,ite_eq_left many] at h
  have aligned:=sync M P hk whole p w H
  have noMark:w.ear=Option.none:=by have hz:=H.flag;cases e:w.ear <;> simp_all
  obtain ⟨ds,inList,eq⟩:=Ten.ZeroTenMulti.words (word w) H.total noMark bound
  have row:=List.all_eq_true.mp h ds inList
  have nc : decide (long m (word w))=false:=decide_eq_false cut
  simp only [eq,ite_eq_left well,nc,Bool.false_or] at row
  rcases Bool.or_eq_true_iff.mp row with short|box
  · obtain ⟨axis,r,hit,fit⟩:=offer_sound rates rateIndex (eleven m) (word w) _ _ short
    have paid:=DiskCovering.N30.Lower.B17.Unmarked.ZeroCapCatalog.eleven_paid hit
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
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenMulti
