module

public import DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMaps
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapSuffix
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapWheel
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.B17
public import DiskCovering.N27.Lower.B17.PhaseClosure.CompactSourcesPrefix
public import DiskCovering.N27.Lower.B17.PhaseClosure.CompactSourcesWheel
public import DiskCovering.N27.Lower.PhaseClosure.FiniteExitBank

@[expose] public section

/-! Every final B17 exit carries its actual exclusion. The bank order is
original prefix maps, original suffix prefix-map occurrences, selected
ordinary ORIGINAL keys, the six full wheel sources in both global frames,
and the complete original/replayed joint negative-cycle packets.
No saved table membership is treated as an exclusion.
-/
namespace DiskCovering.N27.PhaseClosure.B17ExitBank

open Residual Residual.SourcePathDomain Residual.SourceGraphTransport Posterior.Product
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

attribute [local irreducible] B17CompactSuffixData.rows B17CompactWheelMapsData.rows
  MapInputs.suffixRow MapInputs.wheelRow

def prefixEntry (i : Fin 3311) : FiniteExitBank.Entry 16 := by
  let r := B17PrefixMaps.row i
  refine ⟨r.edgeMask,?_⟩
  change FiniteDispatch.Excluded r.graph
  intro R C hcount l actual outer reverse mapping realization
  exact FiniteDispatch.paired (Or.inr rfl)
    (r.sourceTransport B17PrefixMaps.sources) (r.auxiliaryTransport B17PrefixMaps.sources)
    (r.source_checked B17PrefixMaps.sources (B17PrefixMaps.each_checked i))
    (r.auxiliary_checked B17PrefixMaps.sources (B17PrefixMaps.each_checked i)) rfl
    (CompactSourcesExclusion.prefix_excluded r.source) C hcount actual outer reverse
    mapping realization

def suffixEntry (i : Fin B17CompactSuffixData.rows.size) : FiniteExitBank.Entry 16 := by
  let j := Fin.cast B17CompactSuffixData.count i
  let r := MapInputs.suffixRow j
  have gate := MapSuffix.each j
  unfold MapInputs.suffixAt at gate
  have h := MapInputs.prefixChecked r (MapPackets.each r.source) gate
  refine ⟨r.edgeMask,?_⟩
  change FiniteDispatch.Excluded r.graph
  intro R C hcount l actual outer reverse mapping realization
  exact FiniteDispatch.paired (Or.inr rfl)
    (r.sourceTransport B17PrefixMaps.sources) (r.auxiliaryTransport B17PrefixMaps.sources)
    (r.source_checked B17PrefixMaps.sources h) (r.auxiliary_checked B17PrefixMaps.sources h) rfl
    (CompactSourcesExclusion.prefix_excluded r.source) C hcount actual outer reverse
    mapping realization

def wheelEntry (i : Fin B17CompactWheelMapsData.rows.size) : FiniteExitBank.Entry 16 := by
  let j := Fin.cast B17CompactWheelMapsData.count i
  let r := MapInputs.wheelRow j
  have h : r.check CompactSources.wheelData CompactSources.wheelAuxiliary=true :=
    MapInputs.wheelChecked j (MapWheel.each j)
  refine ⟨r.mask CompactSources.wheelData CompactSources.wheelAuxiliary,?_⟩
  intro R C hcount l actual outer reverse mapping realization
  exact r.excluded CompactSources.wheelData CompactSources.wheelAuxiliary (Or.inr rfl) h
    (CompactSourcesExclusion.wheel_excluded r.source) C hcount actual outer reverse
    mapping realization

def pathEntry (i : Fin 15655) : FiniteExitBank.Entry 16 := Posterior.PathCycle.b17Entry i

end DiskCovering.N27.PhaseClosure.B17ExitBank
