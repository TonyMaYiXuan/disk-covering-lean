module

public import DiskCovering.N16.Lower.Classification.FaceSlots

@[expose] public section

namespace DiskCovering.N16.Lower.Candidate

/-! The finite graph types shared by the candidate certificate and geometry.
   Keeping these definitions independent prevents finite arithmetic modules
   from importing the analytic candidate construction. -/

abbrev Node := Fin 38
abbrev Edge := Fin 54
abbrev FreeNode := Fin 26

def freeNode (i : FreeNode) : Node := ⟨12 + i.val, by omega⟩

end DiskCovering.N16.Lower.Candidate
