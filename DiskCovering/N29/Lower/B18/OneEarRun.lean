module

public import DiskCovering.N29.Lower.B18.OneEarData
public import DiskCovering.N29.Lower.B18.EarBankGeometry
meta import DiskCovering.N29.Lower.B18.OneEarData
meta import DiskCovering.N29.Lower.B18.EarBankGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.OneEar
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open scoped BigOperators Classical

def heads (t : Fin 16) : Finset (Fin 9) := Finset.univ.filter fun i => (types.get t).2.testBit i.val
def fan (t : Fin 16) := (types.get t).1
def faces (t : Fin 16) := DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.physicalLabels (heads t) 0 (fan t).val
def verified (t : Fin 16) : Bool := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.verifiedFor (edgesFor (faces t)) (rows.get t) ∅

theorem coverage : ∀ B : Finset (Fin 9),B.card=1 → ∀ j∈live B,∀ k : Fin 5,3≤k.val →
    ∃ t : Fin 16,heads t=DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank.relative B j ∧ fan t=k := by native_decide
def probe : Fin 16 := 15
theorem probe_key : heads probe={7} ∧ fan probe=4 := by native_decide
theorem probe_ok : verified probe=true := by native_decide

end DiskCovering.N29.Lower.B18.Classification.Eighteen.OneEar
