module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenMany
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNeutral
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBareThree
public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenCoupled
public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenTips
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroOneSoft
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroOnePhysical
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenRestored
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroShortCap
public import DiskCovering.N30.Lower.B17.FullStars.FullStarFast
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarFast

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFinalTrials
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBaseTests DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Rings.RingMesh
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def single (m : Fin 664) (w : Code 11) :=
  !localDegrees m w || DiskCovering.N30.Lower.B17.Unmarked.ZeroOneSoft.attempted m w || FullStars.FullStarFast.failsBareFast m (originalWord w) ||
    DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenRestored.attempted m w false || DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenPaths.attempted m w ||
    !DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFan.possible m w || DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenRestored.inOrbit m w || DiskCovering.N30.Lower.B17.Unmarked.ZeroOnePhysical.attempted m w

def middle (m : Fin 664) : Code 11→Bool :=
  let last:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenTerminal.attempted m
  fun w=> !localDegrees m w || DiskCovering.N30.Lower.B17.Unmarked.ZeroShortCap.rejected (positionTable.get m).2 w ||
    Three.ZeroThreeElevenCoupled.attempted m w || Three.ZeroThreeElevenPairs.attempted m w || DiskCovering.N30.Lower.B17.Unmarked.ZeroOneSoft.attempted m w ||
    FullStars.FullStarFast.failsBareFast m (originalWord w) || DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenRestored.attempted m w false || !DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFan.possible m w ||
    last w || DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenRestored.attempted m w

/-- Separate the real cap stratum before constructing any rod or angle candidate. -/
def rangeScan (lo hi : Nat) (test : Fin 664 → Code 11 → Bool) (m : Fin 664) :=
  let n:=(shellCaps 11 (eleven m)).card
  if n<lo ∨ hi<n ∨ deep m=true then true else
    DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSearch.scanWith m (DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNeutral.available (fee m).1 (fee m).2) (test m)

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
    single ⟨p.model.val,lim⟩ (word w)=false ∧ middle ⟨p.model.val,lim⟩ (word w)=false:=by
  have valid:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBaseTests.physical M P hk two hm hb whole S none p lim placed w H deg low
  have N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim placed
  have sync:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.sync M P hk whole p w H
  have interior:=source_low M P hk two hm hb whole p w placed H low
  have pair:=Three.ZeroThreeElevenCoupled.physical M P hk two hm hb whole S none p lim placed w H low
  have shared:=Three.ZeroThreeElevenPairs.physical M P hk two hm hb whole S none p lim placed w H low
  have soft:=DiskCovering.N30.Lower.B17.Unmarked.ZeroOneSoft.physical M P hk two hm hb whole S none p lim placed w H low
  have paths:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenPaths.physical M P hk hb hm whole N sync none
  have angular:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFan.physical M P hk hb whole N sync none
  have real:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenRestored.physical M P hk hb hm whole S none interior N sync
  have firstPrice:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenRestored.physical M P hk hb hm whole S none interior N sync false
  have reindexed:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenRestored.orbit_physical M P hk hb hm whole S none interior N sync
  have fields:=DiskCovering.N30.Lower.B17.Unmarked.ZeroOnePhysical.physical M P hk hb hm whole N sync none
  have tail:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenTerminal.physical M P hk hb hm whole N sync none
  have short:=DiskCovering.N30.Lower.B17.Unmarked.ZeroShortCap.physical M P hk whole hm hb none (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.motion p) N sync
  have used : DiskCovering.N30.Lower.B17.Unmarked.ZeroShortCap.rejected (positionTable.get (⟨p.model.val,lim⟩:Fin 664)).2 (word w)=false:=by
    rw [position_at];exact short
  have facts:=factors valid
  have hstar : FullStars.FullStarFast.failsBareFast ⟨p.model.val, lim⟩ (originalWord (word w)) = false :=
    (FullStars.FullStarFast.failsBareFast_eq _ _).trans facts.2
  simp only [single,middle,facts.1,hstar,pair,shared,soft,paths,angular,real,firstPrice,reindexed,fields,tail,
    used,Bool.not_true,Bool.false_or,and_self]

include hm hb in
theorem range_excluded (S : Classification.OriginalShape.Shape M P) (none : ears D=0)
    (p : Whole.Eleven.ElevenCatalog.Placement) (lim : p.model.val<664)
    (placed : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (deg : Whole.Eleven.ElevenWord.DegreeRules p.model w) (low : ∃j,Whole.Eleven.ElevenWord.degree p.model w j≤5)
    {lo hi : Nat} {test : Fin 664 → Code 11 → Bool}
    (bottom : lo≤(shellCaps 11 (eleven ⟨p.model.val,lim⟩)).card)
    (top : (shellCaps 11 (eleven ⟨p.model.val,lim⟩)).card≤hi)
    (checked : rangeScan lo hi test ⟨p.model.val,lim⟩=true)
    (physicalValue : test ⟨p.model.val,lim⟩ (word w)=false) : False:=by
  let m:Fin 664:=⟨p.model.val,lim⟩
  have original:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBaseTests.deep_real M P hk two hm hb whole none p lim placed
  have included:¬((shellCaps 11 (eleven m)).card<lo ∨ hi<(shellCaps 11 (eleven m)).card ∨ deep m=true):=by
    rintro (h|h|h)
    · exact (Nat.not_lt_of_ge bottom) h
    · exact (Nat.not_lt_of_ge top) h
    · rw [original] at h;exact Bool.false_ne_true h
  change (if (shellCaps 11 (eleven m)).card<lo ∨ hi<(shellCaps 11 (eleven m)).card ∨ deep m=true then true
    else DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSearch.scanWith m (DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNeutral.available (fee m).1 (fee m).2) (test m))=true at checked
  rw [ite_eq_right included] at checked
  obtain ⟨v,vm,s,sm,e⟩:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNecklaces.physical M P hk two hm hb whole S none p lim placed w H deg low
  have outer:=Three.ZeroThreeElevenRoles.physical M P hk two hm hb whole S none p lim placed w H low
  have neutral:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNeutral.physical M P hk two hm hb whole S none p lim placed w H low
  have hit:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSearch.foundWith checked vm sm e outer neutral
  rw [physicalValue] at hit
  exact Bool.false_ne_true hit

end
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFinalTrials
