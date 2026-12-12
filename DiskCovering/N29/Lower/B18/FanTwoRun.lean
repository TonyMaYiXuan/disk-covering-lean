module

public import DiskCovering.N29.Lower.B18.FanTwoData
public import DiskCovering.N29.Lower.B18.PortCost
meta import DiskCovering.N29.Lower.B18.FanTwoData
meta import DiskCovering.N29.Lower.B18.PortCost

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.FanTwo
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost

def role (row : Fin 37) : Finset (Fin 9) := Finset.univ.filter (fun i => (addresses.get row).testBit i.val)
def verified (row : Fin 37) := verifiedFor (edgesFor (labelFor 2)) (rows.get row) (role row)

theorem keys : ∀ B : Finset (Fin 9),B.card≤2 → (∀ i∈B,slot i 1∉B) → ∃ row : Fin 37,role row=B := by native_decide

def probe : Fin 37 := ⟨36,by decide⟩
theorem probe_key : role probe={8} := by native_decide
theorem probe_ok : verified probe=true := by native_decide

end DiskCovering.N29.Lower.B18.Classification.Eighteen.FanTwo
