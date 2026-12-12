module

public import DiskCovering.N30.Lower.B18.K9.Shell.Score

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineScore
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open B15.PositiveCells.ShellFan
open scoped BigOperators Classical

def strongRate (n m : Nat) (i : Fin 9):=if n=3 ∧ m≠i.val+1 then 2374 else rate n m i
def enhanced (w : Fin 9→Nat) (m : Nat) := ∑i,strongRate (w i) m i

noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}
variable {a b : Nat} (T : Marking M P hk a b) (whole : originalBlock M.root=interiorSites M.diagram.center)

theorem enhanced_earned (hb : M.diagram.B=18) (few : ears M.diagram≤1) (B : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding)
    (jumps : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole B) (good : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.GoodCut B (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole)) :
    (enhanced (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole) B.mark:ℝ)/10000≤∑s,Fans.Four.B18Actual.FourFanGain.received M P whole s few:=by
  let e : Fin 9≃Fin P.size:=(Equiv.addLeft (T.base.cast hk)).trans (finCongr hk.symm)
  rw [←e.sum_comp (fun s=>Fans.Four.B18Actual.FourFanGain.received M P whole s few)]
  unfold enhanced
  rw [Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  have hsh : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val = e i := by simp [e, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell, Classification.TwoFanTours.index]
  rw [← hsh]
  by_cases t : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=3 ∧ B.mark≠i.val+1
  · have single (j : Fin (width M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val))) : jump M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) j=1:=by
      rw [jumps i j,ite_eq_right (fun h=>t.2 h.1)]
    have ht1 : Planar.B18Actual.RunGeometry.steps M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) = 3 := by
      have h' : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val = Classification.TwoFanTours.index hk T.base i := by simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell]
      rw [h']; exact t.1
    have improved:=Fans.Three.B18Actual.ThreeFanGain.strong M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) hb few ht1 single
    simp only [strongRate,ite_eq_left t]
    norm_num at improved ⊢
    exact improved
  · rw [strongRate,ite_eq_right t];exact on_receiver T whole hb few i B jumps good

end
end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineScore
