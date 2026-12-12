module

public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenFront
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Zero11ThreePairs
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreePairs.Zero11ThreePairs

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenPairs
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Eleven.ZeroElevenBase
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def request (rates : List DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.Rate) (index : Book) (m : Fin 664) (w : Code 11) :=
  let fs:=eleven m
  let t:=fee m
  let axes:=(rotations 11).map (fun s=>(s,signature (movingWord w s)))
  offer rates index fs w t.1 t.2 (capsList 11 fs) axes

def index := book Certificates.Eleven.ThreePairs.Zero11ThreePairs.rows

def attempted := request Certificates.Eleven.ThreePairs.Zero11ThreePairs.rows index

def modelTable : Array (Cells × ℚ × ℚ × List Cell) :=
  Array.ofFn fun m : Fin 664 =>
    let fs := eleven m
    let t := fee m
    (fs, t.1, t.2, capsList 11 fs)

def requestArr (rates : Array DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.Rate) (index : Book)
    (m : Fin 664) (w : Code 11) : Bool :=
  let (fs, t1, t2, caps) := modelTable.getD m.val (∅, 0, 0, [])
  let axes := (rotations 11).map (fun s => (s, signature (movingWord w s)))
  (requests index caps axes).any (available rates fs w t1 t2)

theorem request_eq_arr (rates : List DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.Rate) (index : Book)
    (m : Fin 664) (w : Code 11) :
    request rates index m w = requestArr rates.toArray index m w := by
  have hm : modelTable.getD m.val (∅, 0, 0, []) =
      (eleven m, (fee m).1, (fee m).2, capsList 11 (eleven m)) := by
    unfold modelTable
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left m.isLt, Option.getD_some]
  unfold request requestArr offer
  rw [hm]

def rowsArr : Array DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.Rate :=
  Certificates.Eleven.ThreePairs.Zero11ThreePairs.rows.toArray

def attemptedFast : Fin 664 → Code 11 → Bool := requestArr rowsArr index

@[csimp] theorem attempted_eq_fast : attempted = attemptedFast := by
  funext m w
  exact request_eq_arr Certificates.Eleven.ThreePairs.Zero11ThreePairs.rows index m w

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)

include hm hb in
theorem forbid (rates : List DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.Rate) (ix : Book)
    (verified : rates.all (fun r=>decide (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chartOK 11 r) && DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.check 11 r)=true)
    (S : Classification.OriginalShape.Shape M P) (no : ears M.diagram=0) (p : Whole.Eleven.ElevenCatalog.Placement)
    (lim : p.model.val<664) (place : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (l : ∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5) : request rates ix ⟨p.model.val,lim⟩ (word w)=false:=by
  let m:Fin 664:=⟨p.model.val,lim⟩
  cases e:request rates ix m (word w) with
  | false=>rfl
  | true=>
    obtain ⟨s,r,hit,use⟩:=offer_sound rates ix (eleven m) (word w) _ _ e
    have paid:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified r hit)
    exact False.elim (DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.physical M P hk hb whole (Or.inr rfl) hm S no
      (source_low M P hk two hm hb whole p w place H l) (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.motion p)
      (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim place)
      (eleven_atlas m) (sync M P hk whole p w H) s r use (of_decide_eq_true paid.1) paid.2)

include hm hb in
theorem physical (S : Classification.OriginalShape.Shape M P) (no : ears M.diagram=0) (p : Whole.Eleven.ElevenCatalog.Placement)
    (lim : p.model.val<664) (place : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (l : ∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5) : attempted ⟨p.model.val,lim⟩ (word w)=false:=by
  exact forbid M P hk two hm hb whole _ _ Certificates.Eleven.ThreePairs.Zero11ThreePairs.verified.2 S no p lim place w H l

end
end DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenPairs
