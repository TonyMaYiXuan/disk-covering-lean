module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFastBase
public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenPairs
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFastBase
meta import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenPairs

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenMany
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBaseTests DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNecklaces DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def paid (m : Fin 664) (w : Code 11) : Bool :=
  !localDegrees m w || Three.ZeroThreeElevenPairs.attempted m w || star m w || !DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFan.possible m w

def paidFast (m : Fin 664) (w : Code 11) : Bool :=
  !localDegrees m w || Three.ZeroThreeElevenPairs.attempted m w || FullStars.FullStarFast.failsBareFast m (originalWord w) ||
    !DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFan.possible m w

private theorem paidFast_eq (m : Fin 664) : paidFast m = paid m := by
  funext w
  unfold paidFast paid
  rw [FullStars.FullStarFast.failsBareFast_eq]
  rfl

def pairsAt (fs : Cells) (t1 t2 : ℚ) (caps : List Cell) (w : Code 11) : Bool :=
  let axes := (rotations 11).map (fun s => (s, signature (movingWord w s)))
  (requests Three.ZeroThreeElevenPairs.index caps axes).any
    (available Three.ZeroThreeElevenPairs.rowsArr fs w t1 t2)

private theorem pairsAt_eq (m : Fin 664) (w : Code 11) :
    pairsAt (eleven m) (fee m).1 (fee m).2 (capsList 11 (eleven m)) w =
      Three.ZeroThreeElevenPairs.attempted m w := by
  rw [Three.ZeroThreeElevenPairs.attempted_eq_fast]
  unfold pairsAt Three.ZeroThreeElevenPairs.attemptedFast Three.ZeroThreeElevenPairs.requestArr
  have hm : Three.ZeroThreeElevenPairs.modelTable.getD m.val (∅, 0, 0, []) =
      (eleven m, (fee m).1, (fee m).2, capsList 11 (eleven m)) := by
    unfold Three.ZeroThreeElevenPairs.modelTable
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left m.isLt, Option.getD_some]
  rw [hm]

def scan (m : Fin 664) : Bool :=
  if (shellCaps 11 (eleven m)).card<5 ∨ deep m=true then true else
    DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSearch.scan m (paid m)

def scanFast (m : Fin 664) : Bool :=
  let fs := eleven m
  if (shellCaps 11 fs).card<5 ∨ deep m=true then true else
    let pos := positions m
    let inner := innerArr m
    let edges := adjEdges m
    let tax := fee m
    let caps := capsList 11 fs
    let c := core m
    DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSearch.scanWithTax tax (fun _ => false) fun w =>
      !ZeroElevenFastBase.localDegreesAt pos inner edges m w ||
        pairsAt fs tax.1 tax.2 caps w ||
        FullStars.FullStarFast.failsBareFast m (originalWord w) ||
        !DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFan.possibleWith c fs w

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem certifiedFast : ∀m : Fin 664,scanFast m=true:=by native_decide

private theorem certified : ∀m : Fin 664,scan m=true:=fun m => by
  have h := certifiedFast m
  unfold scanFast at h
  unfold scan
  dsimp only at h ⊢
  split at h
  next hskip => rw [ite_eq_left hskip]
  next hkeep =>
    rw [ite_eq_right hkeep]
    let testFn : Code 11 → Bool := fun w =>
      !ZeroElevenFastBase.localDegreesAt (positions m) (innerArr m) (adjEdges m) m w ||
        pairsAt (eleven m) (fee m).1 (fee m).2 (capsList 11 (eleven m)) w ||
        FullStars.FullStarFast.failsBareFast m (originalWord w) ||
        !DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFan.possibleWith (core m) (eleven m) w
    have hscan : DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSearch.scan m testFn = true := h
    have hfun : testFn = paid m := by
      funext w
      dsimp only [testFn]
      rw [ZeroElevenFastBase.localDegreesAt_eq, pairsAt_eq, FullStars.FullStarFast.failsBareFast_eq,
        DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFan.possibleWith_eq]
      rfl
    rw [hfun] at hscan
    exact hscan

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb in
theorem physical (S : Classification.OriginalShape.Shape M P) (none : ears D=0) (p : Whole.Eleven.ElevenCatalog.Placement)
    (lim : p.model.val<664) (placed : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (deg : Whole.Eleven.ElevenWord.DegreeRules p.model w) (low : ∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5) :
    paid ⟨p.model.val,lim⟩ (word w)=false:=by
  let m:Fin 664:=⟨p.model.val,lim⟩
  have valid:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBaseTests.physical M P hk two hm hb whole S none p lim placed w H deg low
  have N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim placed
  have sync:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.sync M P hk whole p w H
  have pair:=Three.ZeroThreeElevenPairs.physical M P hk two hm hb whole S none p lim placed w H low
  have angular:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFan.physical M P hk hb whole N sync none
  have facts:=factors valid
  simp only [paid,facts.1,pair,facts.2,angular,Bool.not_true,Bool.false_or]

include hm hb in
theorem excluded (S : Classification.OriginalShape.Shape M P) (none : ears D=0) (p : Whole.Eleven.ElevenCatalog.Placement)
    (lim : p.model.val<664) (placed : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (deg : Whole.Eleven.ElevenWord.DegreeRules p.model w) (low : ∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5)
    (numerous : 5≤(shellCaps 11 (eleven ⟨p.model.val,lim⟩)).card) : False:=by
  let m:Fin 664:=⟨p.model.val,lim⟩
  have notDeep:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBaseTests.deep_real M P hk two hm hb whole none p lim placed
  have small:¬((shellCaps 11 (eleven m)).card<5 ∨ deep m=true):=by
    rintro (h|h)
    · exact (Nat.not_lt_of_ge numerous) h
    · dsimp only [m] at h; rw [notDeep] at h; exact Bool.false_ne_true h
  obtain ⟨v,vm,s,sm,e⟩:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNecklaces.physical M P hk two hm hb whole S none p lim placed w H deg low
  have all:=certified m
  rw [scan,ite_eq_right small] at all
  have outer:=Three.ZeroThreeElevenRoles.physical M P hk two hm hb whole S none p lim placed w H low
  have hit:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSearch.found all vm sm e outer
  dsimp only [m] at hit
  rw [physical M P hk two hm hb whole S none p lim placed w H deg low] at hit
  exact Bool.false_ne_true hit

end
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenMany
