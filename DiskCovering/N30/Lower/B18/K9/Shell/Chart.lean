module

public import DiskCovering.N30.Lower.B18.K9.Shell.Table
public import DiskCovering.N30.Lower.B18.OriginalEarsTwo
public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Exit

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineChart

open DiskCovering.N30.Lower.Classification Classification.EighteenFan.Dominant.Triangle Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

open scoped BigOperators

variable {ρ : ℝ} (M : StrictModel ρ) (P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data M.diagram.center (originalBlock M.root))
    (hk : P.size = 9) (whole : originalBlock M.root = interiorSites M.diagram.center)
    (hb : M.diagram.B = 18)

/-- The same marking determines all 13 inner rows, the complete owner word and its cut. -/
structure Data where
  left : Nat
  middle : Nat
  legal : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape left middle
  marking : Marking M P hk left middle
  cut : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding
  noShift : cut.shift = 0
  forward : cut.back = false
  markBound : cut.mark ≤ 9
  jumps : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord marking whole cut
  goodCut : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.GoodCut cut (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word marking whole)
  table : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table M.diagram hb
    (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.sourceFor left middle cut (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word marking whole))
  total : ∑ i, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word marking whole i = 18
  maxStep : ∀ i, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word marking whole i ≤ 4

/-- Every original nine-shell diagram with zero or one outer ear supplies one complete chart. -/
theorem exists_actual (hm : M.diagram.m = 30) (few : ears M.diagram ≤ 1) :
    Nonempty (Data M P hk whole hb) := by
  have make {a c : Nat} (ok : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape a c) (T : Marking M P hk a c) :
      Nonempty (Data M P hk whole hb) := by
    obtain ⟨b, s, d, n, j, g⟩ := DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.physical_cut_valid T whole few
    exact ⟨⟨a,c,ok,T,b,s,d,n,j,g,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.original_table T whole hb ok few b s d j,
      DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.total T whole hb few,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.cap T whole hm hb few⟩⟩
  rcases physical_markings M P hk hb hm whole with h | h | h
  · exact h.elim fun t => make (a:=2) (c:=3) (by simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape]) t
  · exact h.elim fun t => make (a:=2) (c:=4) (by simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape]) t
  · exact h.elim fun t => make (a:=3) (c:=3) (by simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape]) t

/-- The sole alternative to a marked chart is exactly two original ears. -/
theorem two_or_chart (hm : M.diagram.m = 30) :
    ears M.diagram = 2 ∨ Nonempty (Data M P hk whole hb) := by
  have limit := DiskCovering.N30.Lower.B18.OriginalEars.at_most_two M hm hb
  by_cases two : ears M.diagram = 2
  · exact Or.inl two
  · exact Or.inr (exists_actual M P hk whole hb hm (by omega))

end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineChart
