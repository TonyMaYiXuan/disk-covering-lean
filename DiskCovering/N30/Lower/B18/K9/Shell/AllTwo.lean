module

public import DiskCovering.N30.Lower.B18.K9.Shell.Contraction.Data
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineAllTwo
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.EighteenFan.Dominant.Triangle Classification.B17Profile.Outer.SeventeenProfile

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=9) (whole : originalBlock M.root=interiorSites M.diagram.center) (hb : M.diagram.B=18)

include hb in
theorem equal_uncut (T : Marking M P hk 3 3) (zero : ears M.diagram=0)
    (shape : ∀i,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=2) : False := by
  have few : ears M.diagram≤1:=by omega
  have straight : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral 0 0):=by
    rcases DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.cut_word whole few with ⟨_,plain⟩|⟨one,_,_⟩
    · intro i j;simpa [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral] using plain _ j
    · omega
  let A:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.original_table T whole hb (by simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape]) few
    (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral 0 0) rfl rfl straight
  have table : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table M.diagram hb Equal.B18Actual.NineEqualMotion.fs:=by
    simpa only [Equal.B18Actual.NineEqualMotion.fs,funext shape] using A
  obtain ⟨F⟩:=Lenses.B18Actual.LensWindows.from_table table
  exact Equal.B18Actual.NineEqualContract.sound _ Contraction.B18Actual.NineContraction.known _ _ _ Contraction.B18Actual.NineContraction.verified
    (Equal.B18Actual.NineEqualContract.initial _) F M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le

include hb in
theorem excluded {a b : Nat} (T : Marking M P hk a b) (hm : M.diagram.m=30)
    (triangle : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape a b) (shape : ∀i,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=2) : False := by
  have few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  obtain ⟨bnd,_,_,limit,jumps,fit⟩:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.physical_cut_valid T whole few
  have domain : (a,b)=(2,3) ∨ (a,b)=(2,4) ∨ (a,b)=(3,3):=by
    simpa [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape] using triangle
  rcases domain with e|e|e
  · obtain ⟨rfl,rfl⟩:=Prod.mk.inj e
    exact Balanced.B18Actual.NineBalanced.original M P hk whole hb 0 T few shape bnd limit jumps fit (Or.inl (by decide))
  · obtain ⟨rfl,rfl⟩:=Prod.mk.inj e
    exact Balanced.B18Actual.NineBalanced.original M P hk whole hb 1 T few shape bnd limit jumps fit (Or.inl (by decide))
  · obtain ⟨rfl,rfl⟩:=Prod.mk.inj e
    by_cases no : ears M.diagram=0
    · exact equal_uncut M P hk whole hb T no shape
    · have one : ears M.diagram=1:=by omega
      have pos:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.mark_positive T whole one bnd jumps
      exact Balanced.B18Actual.NineBalanced.original M P hk whole hb 2 T few shape bnd limit jumps fit (Or.inr (by omega))

end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineAllTwo
