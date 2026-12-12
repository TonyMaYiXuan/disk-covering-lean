module

public import DiskCovering.N30.Lower.B15.PositiveCells.ResidualAngles
public import DiskCovering.N30.Lower.B15.PositiveCells.StarLimit
meta import DiskCovering.N30.Lower.B15.PositiveCells.ResidualAngles
meta import DiskCovering.N30.Lower.B15.PositiveCells.StarLimit

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.ResidualRows
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.FaceStressModel Classification.MinimumStress Classification.LocalBalance
open DiskCovering.N30.Lower.B15.Annulus DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows DiskCovering.N30.Lower.B15.PositiveCells.HighLabels DiskCovering.N30.Lower.B15.PositiveCells.ShellFan

/-- Only the word and the weights determine the physical rows of the
phase certificate. Its spatial and angular Gram forms are checked by Phases. -/
def bandRow (c : DiskCovering.N30.Lower.B15.Phases.Certificate) : Row :=
  ⟨[],c.word,c.weights,[],0,0,0,[]⟩

theorem same_rods (c : DiskCovering.N30.Lower.B15.Phases.Certificate) : (bandRow c).rods=c.rods := by
  simp [bandRow,Annulus.Row.rods,Phases.Certificate.rods,centralLegs]

structure CheckedBand (c : DiskCovering.N30.Lower.B15.Phases.Certificate) : Prop where
  small : c.word.length≤12
  labels : DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence.Labels (bandRow c)
  rods : certified (bandRow c)=true
  boundary : cancels (outerCycle++(cutCycle c.word).map Prod.swap) (band c.word)=true
  count : (band c.word).length+17=43

private theorem first : CheckedBand Phases.Block000.cert := by
  constructor
  · rw [Phases.Block000.word_eq];decide
  · constructor <;> native_decide
  · native_decide
  · rw [Phases.Block000.word_eq];native_decide
  · rw [Phases.Block000.word_eq];decide

theorem second : CheckedBand Phases.Block001.cert := by
  constructor
  · rw [Phases.Block001.word_eq];decide
  · constructor <;> native_decide
  · native_decide
  · rw [Phases.Block001.word_eq];native_decide
  · rw [Phases.Block001.word_eq];decide

private theorem second_owners : ∀ k : Fin (band Phases.Block001.cert.word).length,
    ∃ j : Fin 15,DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.left j∈DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.vertices ((band Phases.Block001.cert.word).get k) := by
  rw [Phases.Block001.word_eq]
  native_decide

noncomputable section
open scoped BigOperators
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hall : originalBlock M.root=interiorSites M.diagram.center) (hB : M.diagram.B=15)
include hB

private theorem ordered {c : DiskCovering.N30.Lower.B15.Phases.Certificate} (S : DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows.Source M (bandRow c))
    (exit : DiskCovering.N30.Lower.B15.Phases.OrderedExcludes c)
    (cost : area (cutCycle c.word) (Z M S.reversed S.name)≤(17*(tri:ℝ)-(c.tax:ℝ))*(radiusCap:ℝ)^2) : False := by
  obtain ⟨t,place,turn,step⟩:=DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows.lifted M hB S.pins
  obtain ⟨weights,stress⟩:=minimum_resolved M
  refine exit (Z M S.reversed S.name) t ?_ place cost turn step
  intro e he
  exact rod_cost M hB stress.toBalanced _ _ e (S.incidence e (by rw [same_rods c];exact he))

/-- Every row and every switch in the ordered phase certificate lives on
one and the same limiting diagram. The cutoff uses the unused faces of
that diagram, with its exact signed oriented areas. -/
theorem first_excluded (hN : M.count≤30) {b : ℕ} {rev : Bool}
    (fit : Fits (word M P hall) firstResidual b rev) : False := by
  let c:=Phases.Block000.cert
  have hit : Fits (word M P hall) c.word b rev:=by simpa only [c,Phases.Block000.word_eq] using fit
  obtain ⟨chart⟩:=chart_of_window M P hall hB (bandRow c) rfl first.small (window_of_fits M P hall hit)
  let L:=DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence.freeze M first.labels chart
  let S:=DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.source (DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.unordered L rfl) first.rods
  have cost:=DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows.cut_upper M hB hN S (DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.tags L rfl first.rods)
    (DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.labelledBand L rfl first.rods) first.boundary first.count
  apply ordered M hB S DiskCovering.N30.Lower.B15.Phases.first_ring_exit
  simpa only [c,bandRow,Phases.Block000.tax_eq,Rat.cast_zero,sub_zero,Nat.cast_ofNat] using cost

theorem second_low_excluded (hN : M.count≤30) {b : ℕ} {rev : Bool}
    (fit : Fits (word M P hall) secondResidual b rev)
    {z : Fin (original M).val.m} (deep : z∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites (original M).val.center)
    (low : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors (original M).val.center z).card≤5) : False := by
  let c:=Phases.Block001.cert
  have hit : Fits (word M P hall) c.word b rev:=by simpa only [c,Phases.Block001.word_eq] using fit
  obtain ⟨chart⟩:=chart_of_window M P hall hB (bandRow c) rfl second.small (window_of_fits M P hall hit)
  let L:=DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence.freeze M second.labels chart
  let S:=DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.source (DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.unordered L rfl) second.rods
  have cost:=DiskCovering.N30.Lower.B15.PositiveCells.StarLimit.paid_cut M L rfl second.rods hB hN second.boundary second.count second_owners deep low
  apply ordered M hB S DiskCovering.N30.Lower.B15.Phases.second_low_deep_exit
  simpa only [c,S,bandRow,Phases.Block001.tax_eq,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using cost

/-- Of the two residual eleven-shell receiver words, only the second can
occur in a strict B15 competitor. -/
theorem only_second (hN : M.count≤30) (size : P.size=11) :
    ∃ b rev,Fits (word M P hall) secondResidual b rev := by
  rcases residual M P hall hB hN (Or.inl size) with ⟨b,rev,fit⟩|last
  · exact (first_excluded M P hall hB hN fit).elim
  · exact last

include hall in
theorem high_deep (hN : M.count≤30) (size : P.size=11)
    {z : Fin (original M).val.m} (deep : z∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites (original M).val.center) :
    6≤(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors (original M).val.center z).card := by
  obtain ⟨b,rev,fit⟩:=only_second M P hall hB hN size
  by_contra! lo
  exact second_low_excluded M P hall hB hN fit deep (by omega)

end
end DiskCovering.N30.Lower.B15.PositiveCells.ResidualRows
