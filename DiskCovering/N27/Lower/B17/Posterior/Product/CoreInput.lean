module

public import DiskCovering.N27.Lower.PhaseClosure.EightOriginalData
public import DiskCovering.N27.Lower.PhaseClosure.OneDeepCoreFramesNineData
public import DiskCovering.N27.Lower.PhaseClosure.ProductNetwork

@[expose] public section

namespace DiskCovering.N27.PhaseClosure.B17ProductFinite

open Classification ProductContext ProductNetwork

theorem hs : 17+10=27 := rfl

def coresEight (key : Fin 1320) : Fin 10 → Fin 10 → Bool :=
  (EightOriginalData.original key).graph.adj

def coresNine (key : Fin 2002) : Fin 10 → Fin 10 → Bool :=
  (OneDeepCoreFramesNineData.original key).adj

def coreAt {count : Nat} (cores : Fin count → Fin 10 → Fin 10 → Bool) (i : Fin count) : Bool :=
  GraphBitset.checkBinding (ofFaces (ActualFiniteNetwork.centralFaces hs (cores i))).mask
    (ActualFiniteNetwork.coreEdge hs (cores i))

theorem coreCheck_of_each {count : Nat} (cores : Fin count → Fin 10 → Fin 10 → Bool)
    (h : ∀ i, coreAt cores i = true) : coreCheck hs cores = true := by
  apply List.all_eq_true.mpr
  intro i _
  simpa only [ProductNetwork.coreFactor_get, coreAt] using h i

end DiskCovering.N27.PhaseClosure.B17ProductFinite
