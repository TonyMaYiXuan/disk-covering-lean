module

public import DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMaps
public import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle01
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.B17
public import DiskCovering.N27.Lower.B17.PhaseClosure.CompactSourcesPrefix
public import DiskCovering.N27.Lower.B17.PhaseClosure.CompactSourcesWheel
public import DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteExitBank

@[expose] public section

/-! Every final B17 exit carries its actual exclusion. The bank order is
original prefix maps, original suffix prefix-map occurrences, selected
ordinary ORIGINAL keys, the six full wheel sources in both global frames,
and the complete original/replayed joint negative-cycle packets.
No saved table membership is treated as an exclusion.
-/
namespace DiskCovering.N27.Lower.B17.PhaseClosure.B17ExitBank

open DiskCovering.N27.Lower.Residual Residual.SourcePathDomain Residual.PhaseClosure.SourceGraphTransport
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

attribute [local irreducible] DiskCovering.N27.Lower.B17.PhaseClosure.B17CompactSuffixData.rows DiskCovering.N27.Lower.B17.PhaseClosure.B17CompactWheelMapsData.rows
  Posterior.Product.MapInputs.suffixRow Posterior.Product.MapInputs.wheelRow

def prefixEntry (i : Fin 3311) : Residual.PhaseClosure.FiniteExitBank.Entry 16 := by
  let r := DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMaps.row i
  refine ⟨r.edgeMask,?_⟩
  change Residual.PhaseClosure.FiniteDispatch.Excluded r.graph
  intro R C hcount l actual outer reverse mapping realization
  exact Residual.PhaseClosure.FiniteDispatch.paired (Or.inr rfl)
    (r.sourceTransport DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMaps.sources) (r.auxiliaryTransport DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMaps.sources)
    (r.source_checked DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMaps.sources (DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMaps.each_checked i))
    (r.auxiliary_checked DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMaps.sources (DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMaps.each_checked i)) rfl
    (DiskCovering.N27.Lower.B17.PhaseClosure.CompactSourcesExclusion.prefix_excluded r.source) C hcount actual outer reverse
    mapping realization

def suffixEntry (i : Fin DiskCovering.N27.Lower.B17.PhaseClosure.B17CompactSuffixData.rows.size) : Residual.PhaseClosure.FiniteExitBank.Entry 16 := by
  let j := Fin.cast Posterior.Product.PhaseClosure.B17CompactSuffixData.count i
  let r := Posterior.Product.MapInputs.suffixRow j
  have gate := Posterior.Product.MapSuffix.each j
  unfold Posterior.Product.MapInputs.suffixAt at gate
  have h := Posterior.Product.MapInputs.prefixChecked r (Posterior.Product.MapPackets.each r.source) gate
  refine ⟨r.edgeMask,?_⟩
  change Residual.PhaseClosure.FiniteDispatch.Excluded r.graph
  intro R C hcount l actual outer reverse mapping realization
  exact Residual.PhaseClosure.FiniteDispatch.paired (Or.inr rfl)
    (r.sourceTransport DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMaps.sources) (r.auxiliaryTransport DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMaps.sources)
    (r.source_checked DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMaps.sources h) (r.auxiliary_checked DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMaps.sources h) rfl
    (DiskCovering.N27.Lower.B17.PhaseClosure.CompactSourcesExclusion.prefix_excluded r.source) C hcount actual outer reverse
    mapping realization

def wheelEntry (i : Fin DiskCovering.N27.Lower.B17.PhaseClosure.B17CompactWheelMapsData.rows.size) : Residual.PhaseClosure.FiniteExitBank.Entry 16 := by
  let j := Fin.cast Posterior.Product.PhaseClosure.B17CompactWheelMapsData.count i
  let r := Posterior.Product.MapInputs.wheelRow j
  have h : r.check Residual.PhaseClosure.CompactSources.wheelData Residual.PhaseClosure.CompactSources.wheelAuxiliary=true :=
    Posterior.Product.MapInputs.wheelChecked j (Posterior.Product.MapWheel.each j)
  refine ⟨r.mask Residual.PhaseClosure.CompactSources.wheelData Residual.PhaseClosure.CompactSources.wheelAuxiliary,?_⟩
  intro R C hcount l actual outer reverse mapping realization
  exact r.excluded Residual.PhaseClosure.CompactSources.wheelData Residual.PhaseClosure.CompactSources.wheelAuxiliary (Or.inr rfl) h
    (DiskCovering.N27.Lower.B17.PhaseClosure.CompactSourcesExclusion.wheel_excluded r.source) C hcount actual outer reverse
    mapping realization

def pathEntry (i : Fin 15655) : Residual.PhaseClosure.FiniteExitBank.Entry 16 := Posterior.PathCycle.b17Entry i

end DiskCovering.N27.Lower.B17.PhaseClosure.B17ExitBank
