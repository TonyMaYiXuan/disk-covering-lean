module

public import DiskCovering.N27.Lower.B15.Classification.B15LayerTables

@[expose] public section

namespace DiskCovering.N27.Classification.B15CentralGrammar

open B15LayerData Residual

def coreFaceSet (c : Fin 80) : Finset (Finset (Fin 12)) :=
  Finset.univ.image (fun f : Fin 13 => Finset.univ.image (coreFaces c f))

def shortFan (w : Fin 15) (j : Fin 9) (i : Fin 15) : Bool :=
  decide ((i.val+15-(B15SupportTargets.support w (prev j)).val)%15 <
    (B15SupportTargets.word w (prev j)).val)

end DiskCovering.N27.Classification.B15CentralGrammar

/-! The faces of the finite B15 classification and their actual realizations. -/
namespace DiskCovering.N27.Classification.B15SourceFaces

open B15LayerData B15CentralGrammar Residual

def support (w : Fin 15) : Finset (Finset ℕ) :=
  Finset.univ.image (fun j : Fin 9 =>
    {15+j.val,15+(next j).val,(B15SupportTargets.support w j).val})

def inner (colors : Fin 9 → Fin 3) : Finset (Finset ℕ) :=
  Finset.univ.image (fun j : Fin 9 => {15+j.val,15+(next j).val,24+(colors j).val})

def fan (w : Fin 15) : Finset (Finset ℕ) :=
  (Finset.univ.filter (fun ij : Fin 15 × Fin 9 => shortFan w ij.2 ij.1=true)).image
    (fun ij => {ij.1.val,(ownerNext ij.1).val,15+ij.2.val})

def core (c : Fin 80) : Finset (Finset ℕ) :=
  (coreFaceSet c).image (fun f => f.image (fun v => 15+v.val))

def fullCore (c : Fin 80) : Finset (Finset ℕ) :=
  support (stateWord (coreState c)) ∪ fan (stateWord (coreState c)) ∪ core c

end DiskCovering.N27.Classification.B15SourceFaces
