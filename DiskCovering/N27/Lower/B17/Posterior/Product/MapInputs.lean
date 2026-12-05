module

public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.N27.Lower.Posterior.StructuralTransport
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapCounts

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.MapInputs

open PhaseClosure Residual Residual.SourceGraphTransport StructuralTransport

abbrev sources := B17PrefixMapsData.source

def packetAt (i : Fin 1155) : Bool :=
  let p := sources i
  decide (p.data.check = true ∧ p.data.positiveScope = true ∧ p.auxiliary.positiveScope = true)

def armPair (i : Fin 1155) : List Arm × List Arm :=
  (active (sources i).data, active (sources i).auxiliary)

@[noinline] def armTable : Vector (List Arm × List Arm) 1155 := Vector.ofFn armPair

theorem row_eq (i : Fin 1155) : armTable.get i = armPair i :=
  congrFun (FiniteTable.vector_get_ofFn armPair) i

def prefixGate (r : B17PrefixMapFamily.Row) : Bool :=
  let arms := armTable.get r.source
  decide (r.sourceFaces.length = (sources r.source).data.geometry.faces.length ∧
    r.auxiliaryFaces.length = (sources r.source).auxiliary.geometry.faces.length ∧
    r.ModeValid sources) &&
    (gate (r.sourceTransport sources) arms.1 && gate (r.auxiliaryTransport sources) arms.2)

theorem prefixChecked (r : B17PrefixMapFamily.Row) (packet : packetAt r.source = true)
    (h : prefixGate r = true) : r.check sources = true := by
  have md : (sources r.source).data.check=true ∧ (sources r.source).data.positiveScope=true ∧
      (sources r.source).auxiliary.positiveScope=true := of_decide_eq_true packet
  have hh := Bool.and_eq_true_iff.mp h
  have hmeta : r.sourceFaces.length = (sources r.source).data.geometry.faces.length ∧
      r.auxiliaryFaces.length = (sources r.source).auxiliary.geometry.faces.length ∧
      r.ModeValid sources := of_decide_eq_true hh.1
  have both := Bool.and_eq_true_iff.mp hh.2
  apply decide_eq_true
  exact ⟨md.1,md.2.1,md.2.2,hmeta.1,hmeta.2.1,
    checked _ (congrArg Prod.fst (row_eq r.source)) both.1,
    checked _ (congrArg Prod.snd (row_eq r.source)) both.2,hmeta.2.2⟩

def prefixRow (i : Fin 3311) : B17PrefixMapFamily.Row :=
  B17PrefixMapsData.rows[i.val]'(by rw [B17PrefixMapsData.original_count]; exact i.isLt)

def suffixRow (i : Fin 2253) : B17PrefixMapFamily.Row :=
  B17CompactSuffixData.rows[i.val]'(by rw [B17CompactSuffixData.count]; exact i.isLt)

def prefixAt (i : Fin 3311) : Bool := prefixGate (prefixRow i)
def suffixAt (i : Fin 2253) : Bool := prefixGate (suffixRow i)

def wheelRow (i : Fin 12) : CompactGraphTransport.Row 17 6 :=
  B17CompactWheelMapsData.rows[i.val]'(by rw [B17CompactWheelMapsData.count]; exact i.isLt)

def wheelAt (i : Fin 12) : Bool :=
  let r := wheelRow i
  let d := CompactSources.wheelData r.source
  let a := CompactSources.wheelAuxiliary r.source
  decide (r.centers.size = 27 ∧ d.check = true ∧ a.check = true ∧
    (r.fixedOwners=true → ∀ j : Fin 17, r.center j.val =
      (r.graph CompactSources.wheelData CompactSources.wheelAuxiliary).owner
      (OwnerFrames.owner r.shift r.reverse j))) &&
    (gate (r.sourceTransport CompactSources.wheelData CompactSources.wheelAuxiliary) (active d) &&
     gate (r.auxiliaryTransport CompactSources.wheelData CompactSources.wheelAuxiliary) (active a))

theorem wheelChecked (i : Fin 12) (h : wheelAt i = true) :
    (wheelRow i).check CompactSources.wheelData CompactSources.wheelAuxiliary = true := by
  let r := wheelRow i
  have both := Bool.and_eq_true_iff.mp h
  have md : r.centers.size = 27 ∧ (CompactSources.wheelData r.source).check = true ∧
      (CompactSources.wheelAuxiliary r.source).check = true ∧
      (r.fixedOwners=true → ∀ j : Fin 17, r.center j.val =
       (r.graph CompactSources.wheelData CompactSources.wheelAuxiliary).owner
       (OwnerFrames.owner r.shift r.reverse j)) := of_decide_eq_true both.1
  have arms := Bool.and_eq_true_iff.mp both.2
  exact decide_eq_true ⟨md.1,md.2.1,md.2.2.1,checked _ rfl arms.1,
    checked _ rfl arms.2, md.2.2.2⟩

end DiskCovering.N27.Posterior.Product.MapInputs
