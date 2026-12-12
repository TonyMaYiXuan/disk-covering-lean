module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Exit
public import DiskCovering.N30.Lower.B18.K10.Ears.Books

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedWord
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B17.Mothers.OneEar B15.PositiveCells.ShellFan K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars
open K9.Shell.Ears.TwoEars.Fan TwoEars.Fan Fans.Four.B18Actual.FourFanWalk DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter

def candidate (W : Word) (v : DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarWordGain.Index W) : Bool:=
  let e:=v.2.1.1;let k:=v.2.1.2;let n:=v.2.2.val
  DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarWordGain.eligible W v && decide (W.width e=2 ∧ DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.steps W e=3 ∧
    ((k.val=0 ∧ n=13) ∨ (k.val=1 ∧ n=0)))
def pair (W : Word) (q : DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarWordGain.Source W) (s : Fin 10) : Bool:=
  let n:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarWordGain.stepCount W s q
  if h:n<14 then candidate W (s,q,⟨_,h⟩) else false
def found (W : Word):= (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarWordGain.doubled W).checkAny (fun p=>Finset.univ.checkAny (pair W p))
def lower (W : Word) := if found W then max (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarWordGain.lower W) DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedExit.quote else DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarWordGain.lower W

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "W" => originalWord M P hk whole

theorem settle (hb : M.diagram.B=18) (one : ears D=1) (v : DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarWordGain.Index W) (hit:candidate W v=true)
    (depth : Nat) (verified : DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedDomain.check depth DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedDomain.initial=true) :
    (DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedExit.quote:ℝ)≤DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside M (9/20):=by
  let a:=shellIdx M P hk v.1
  let s:=shellIdx M P hk v.2.1.1
  let k:=v.2.1.2
  let n:=v.2.2.val
  obtain ⟨eligible,data⟩:=Bool.and_eq_true_iff.mp hit
  obtain ⟨two,triple,oriented⟩:=of_decide_eq_true data
  obtain ⟨trip,ordinary,cut,start⟩:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarWordGain.placement M P hk whole hb one v eligible
  change width M P whole s=2 at two
  have cnt:Planar.B18Actual.RunGeometry.steps M P whole s=3:=(true_offset M P hk whole (mixed_span M P whole (by omega : ears D≤1)) _ _).symm.trans triple
  let first:Fin (width M P whole s):=⟨0,by omega⟩
  let last:Fin (width M P whole s):=⟨1,by omega⟩
  apply DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedExit.physical M P whole hb one DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBooks.plain DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBooks.marked s a two cnt trip ordinary first last
    rfl rfl depth verified
  change jump M P whole s k=2 at cut
  change Planar.B18Actual.RunGeometry.first M P a=path D (left M P whole s k) (2+n) at start
  rcases oriented with ⟨i,d⟩|⟨i,d⟩
  · have same:k=first:=Fin.ext i
    change n=13 at d
    exact Or.inl ⟨same ▸ cut,by simpa only [same,d,Nat.reduceAdd] using start⟩
  · have same:k=last:=Fin.ext i
    change n=0 at d
    exact Or.inr ⟨same ▸ cut,by simpa only [same,d,Nat.add_zero] using start⟩

theorem physical (hb : M.diagram.B=18) (one : ears D=1)
    (depth : Nat) (verified : DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedDomain.check depth DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedDomain.initial=true) :
    (lower W:ℝ)≤DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside M (9/20):=by
  have base:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarWordGain.original M P whole hk hb one
  unfold lower
  split
  next yes=>
    obtain ⟨q,_,hex⟩:=(Finset.checkAny_eq_true _ _).mp yes
    obtain ⟨s,_,paid⟩:=(Finset.checkAny_eq_true _ _).mp hex
    unfold pair at paid
    dsimp only at paid
    split at paid
    next small=>
      have cap:=settle M P hk whole hb one _ paid depth verified
      rw [Rat.cast_max];exact max_le base cap
    next _=>simp at paid
  next _=>exact base

end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedWord
