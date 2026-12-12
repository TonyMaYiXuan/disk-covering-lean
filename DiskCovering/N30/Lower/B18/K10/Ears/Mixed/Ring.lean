module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Mount

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRing
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B17.Mothers.OneEar B15.PositiveCells.ShellFan K9.Shell.Ears.NinePath K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.TwoEars
open DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRealEdges DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal
open scoped Classical BigOperators
noncomputable section
def cutBill {n : Nat} (D : RadialStrictVoronoiCover n radius) {span : MixedSpan D} (A : Cut D span) :=
  K9.Shell.Ears.NinePath.Retained.wedge D A.i (N D (N D A.i))-bill D A.x.val-7.85*(edgeTurn D A.i+edgeTurn D (N D A.i))

def debt : ℚ:=12*(-1.65146)-4.698-4.06

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

/-- Twelve untouched ordinary edges remain. Three consecutive edges incident
to the remote endpoint pay its radius potential; the other nine use the
scalar price. Both orientations have the same degree and the same fee. -/
theorem sum (hb : M.diagram.B=18) (plain : Book false) {span : MixedSpan D} (A : Cut D span)
    (backward : Bool)
    (triple : -4.698≤∑k∈Finset.range 3,earned D (path D A.i ((if backward then 2 else 15)+k)))
    (mixed : -4.06≤cutBill D A+earned D (path D A.i (if backward then 17 else 2))+
        V D 3 (path D A.i (if backward then 17 else 3))) :
    (debt:ℝ)≤cutBill D A+∑j∈Finset.univ\slots D A.i,earned D j:=by
  let z:=path D A.i
  have global (k : Nat) : -1.65146≤earned D (z k):=by
    apply le_trans _ (priced D _)
    dsimp only [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal.flux];linarith only [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOrdinary.ordinary D (z k)]
  have forward (k : Nat) (j : Fin 3) :
      -1.65146+V D j.succ (z k)-V D j.castSucc (z (k+1))≤earned D (z k):=by
    have h:=((regular D plain (z k) j).1).trans (priced D _)
    dsimp only [z];rw [path_step D A.i k];exact h
  have reverse (k : Nat) (j : Fin 3) :
      -1.65146+V D j.succ (z (k+1))-V D j.castSucc (z k)≤earned D (z k):=by
    have h:=((regular D plain (z k) j).2).trans (priced D _)
    dsimp only [z];rw [path_step D A.i k];exact h
  have free (k : Nat) : V D 0 (z k)=0:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.base _
  rw [←DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOuter.near D A.i hb]
  change (debt:ℝ)≤cutBill D A+∑k∈Finset.range 16,earned D (z (2+k))
  dsimp only [debt]
  push_cast
  cases backward
  · have a0:=forward 3 2
    change -1.65146+V D 3 (z 3)-V D 2 (z 4)≤earned D (z 3) at a0
    have a1:=forward 4 1
    change -1.65146+V D 2 (z 4)-V D 1 (z 5)≤earned D (z 4) at a1
    have a2:=forward 5 0
    change -1.65146+V D 1 (z 5)-V D 0 (z 6)≤earned D (z 5) at a2
    rw [free] at a2
    norm_num only [Bool.false_eq_true,ite_false,ite_true,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,add_zero,Nat.reduceAdd] at triple mixed ⊢
    linarith only [mixed,triple,a0,a1,a2,global 6,global 7,global 8,global 9,global 10,global 11,global 12,global 13,global 14]
  · have a0:=reverse 16 2
    change -1.65146+V D 3 (z 17)-V D 2 (z 16)≤earned D (z 16) at a0
    have a1:=reverse 15 1
    change -1.65146+V D 2 (z 16)-V D 1 (z 15)≤earned D (z 15) at a1
    have a2:=reverse 14 0
    change -1.65146+V D 1 (z 15)-V D 0 (z 14)≤earned D (z 14) at a2
    rw [free] at a2
    norm_num only [Bool.false_eq_true,ite_false,ite_true,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,add_zero,Nat.reduceAdd] at triple mixed ⊢
    linarith only [mixed,triple,a0,a1,a2,global 5,global 6,global 7,global 8,global 9,global 10,global 11,global 12,global 13]

include P whole in
theorem physical (hb : M.diagram.B=18) (plain : Book false) {span : MixedSpan D} (A : Cut D span)
    (backward : Bool)
    (triple : -4.698≤∑k∈Finset.range 3,earned D (path D A.i ((if backward then 2 else 15)+k)))
    (mixed : -4.06≤cutBill D A+earned D (path D A.i (if backward then 17 else 2))+
        V D 3 (path D A.i (if backward then 17 else 3))) :
    (7.85+0.45)*(2*Real.pi)+(debt:ℝ)≤DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside M (9/20):=by
  simpa only [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside,show (0.45:ℝ)=9/20 by norm_num] using
    DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.settle_bill M P whole A debt (sum M hb plain A backward triple mixed)

end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRing
