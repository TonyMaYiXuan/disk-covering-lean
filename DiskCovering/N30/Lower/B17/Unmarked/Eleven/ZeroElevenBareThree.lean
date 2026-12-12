module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFastBase
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFastBase

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBareThree
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBaseTests DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNecklaces DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def covered (m : Fin 664) (w : Code 11) : Bool :=
  !viable m w || DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenPaths.attempted m w

def coveredFast (m : Fin 664) (w : Code 11) : Bool :=
  !(localDegrees m w && !annulus m w && !FullStars.FullStarFast.failsBareFast m (originalWord w)) ||
    DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenPaths.attempted m w

private theorem coveredFast_eq (m : Fin 664) : coveredFast m = covered m := by
  funext w
  unfold coveredFast covered viable
  rw [FullStars.FullStarFast.failsBareFast_eq]
  rfl

def run (m : Fin 664) : Bool :=
  if (shellCaps 11 (eleven m)).Nonempty then true else
  DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSearch.scan m (covered m)

def runFast (m : Fin 664) : Bool :=
  if (shellCaps 11 (eleven m)).Nonempty then true else
  let pos := positions m
  let inner := innerArr m
  let edges := adjEdges m
  let c := core m
  let rots := ZeroElevenFastBase.pathsRots m
  let tax := fee m
  DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSearch.scanWithTax tax (fun _ => false) fun w =>
    !ZeroElevenFastBase.localDegreesAt pos inner edges m w ||
      FullStars.FullStarFast.failsBareFast m (originalWord w) ||
      ZeroElevenFastBase.pathsAt m c rots w

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem certifiedFast : ∀ m : Fin 664,runFast m=true:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb in
theorem excluded (S : Classification.OriginalShape.Shape M P) (none : ears D=0) (p : Whole.Eleven.ElevenCatalog.Placement)
    (lim : p.model.val<664) (placed : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (deg : Whole.Eleven.ElevenWord.DegreeRules p.model w) (low : ∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5)
    (bare : shellCaps 11 (eleven ⟨p.model.val,lim⟩)=∅) : False:=by
  let m:Fin 664:=⟨p.model.val,lim⟩
  have valid:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBaseTests.physical M P hk two hm hb whole S none p lim placed w H deg low
  obtain ⟨v,vm,s,sm,eq⟩:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNecklaces.physical M P hk two hm hb whole S none p lim placed w H deg low
  have N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim placed
  have sync:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.sync M P hk whole p w H
  have no:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenPaths.physical M P hk hb hm whole N sync none
  have empty:¬(shellCaps 11 (eleven m)).Nonempty:=by dsimp only [m]; simp [bare]
  have h := certifiedFast m
  rw [runFast, ite_eq_right empty] at h
  dsimp only at h
  let testFn : Code 11 → Bool := fun w =>
    !ZeroElevenFastBase.localDegreesAt (positions m) (innerArr m) (adjEdges m) m w ||
      FullStars.FullStarFast.failsBareFast m (originalWord w) ||
      ZeroElevenFastBase.pathsAt m (core m) (ZeroElevenFastBase.pathsRots m) w
  have hscan : DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSearch.scan m testFn = true := h
  have outer:=Three.ZeroThreeElevenRoles.physical M P hk two hm hb whole S none p lim placed w H low
  have check:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSearch.found hscan vm sm eq outer
  dsimp only [m, testFn] at check
  rw [ZeroElevenFastBase.localDegreesAt_eq, FullStars.FullStarFast.failsBareFast_eq, ZeroElevenFastBase.pathsAt_eq] at check
  have facts := factors valid
  have hstar : FullStars.FullStarZero.fails FullStars.FullStarBareRates.rates (native ⟨p.model.val, lim⟩) (originalWord (word w)) = false :=
    facts.2
  simp only [facts.1, hstar, no, Bool.not_true, Bool.false_or] at check
  exact Bool.false_ne_true check

end
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBareThree
