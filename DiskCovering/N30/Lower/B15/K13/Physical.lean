module

public import DiskCovering.N30.Lower.B15.K13.Choices

@[expose] public section

namespace DiskCovering.N30.Lower.B15.K13.Thirteen
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification Classification.MinimumStress Classification.LocalBalance
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B15.Annulus DiskCovering.N30.Lower.B15.PositiveCells PositiveCells.HighLabels PositiveCells.OriginalRows PositiveCells.ShellFan
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15) (hN : M.count≤30)
variable (P : Data M.diagram.center (originalBlock M.root))
include hB hN

/-- Strict original B15 competitors cannot have thirteen shell sites.
The 28 triangles outside the shell polygon and the remaining 15 triangles
belong to the same original disk throughout the comparison. -/
theorem excluded (hk : P.size=13) : False := by
  let hall:=Classification.ShortCaps.fifteen_block M hB (M.same_count.symm ▸ hN)
  let w:=word M P hall
  have len : w.length=13:=by simp [w,word,hk]
  have digits : ∀ d∈w,d≤2:=by
    intro d hd
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hd
    exact width_le M P hall _ hB
  obtain ⟨weights,stress⟩:=minimum_resolved M
  rcases routes_sound routes all_routes w len (word_sum M P hall hB (by omega)) digits with old|fresh
  · obtain ⟨i,b,rev,hit⟩:=old
    obtain ⟨chart⟩:=source_chart M P hall hB i (window_of_fits M P hall hit)
    exact PositiveCells.BandOccurrence.excluded M hB hN stress.toBalanced i chart
  · obtain ⟨i,b,rev,hit⟩:=fresh
    let r:=Thirteen.entry i
    obtain ⟨gram,check⟩:=Bool.and_eq_true_iff.mp (Thirteen.entry_checked i)
    obtain ⟨empty,length,rods,afford,cancel,count,centers,unique,corners⟩:=of_decide_eq_true check
    have lab : PositiveCells.BandOccurrence.Labels r:=⟨centers,unique,corners⟩
    obtain ⟨chart,_⟩:=chart_names_thirteen M P hall hB r empty length.le (window_of_fits M P hall hit)
    let L:=PositiveCells.BandOccurrence.freeze M lab chart
    let S:=PositiveCells.HighLabels.source (PositiveCells.BandLabels.unordered L empty) rods
    exact actual_band_excluded M hB hN stress.toBalanced r gram afford cancel count S
      (PositiveCells.BandLabels.tags L empty rods) (PositiveCells.BandLabels.labelledBand L empty rods)

end
end DiskCovering.N30.Lower.B15.K13.Thirteen
