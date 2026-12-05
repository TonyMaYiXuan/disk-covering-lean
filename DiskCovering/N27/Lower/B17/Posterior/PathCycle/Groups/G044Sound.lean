module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G044Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G044

def block528 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code528,rows528,rfl,complete528⟩

def entry528 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block528 (text := code528) rfl size528 checked528

def block529 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code529,rows529,rfl,complete529⟩

def entry529 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block529 (text := code529) rfl size529 checked529

def block530 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code530,rows530,rfl,complete530⟩

def entry530 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block530 (text := code530) rfl size530 checked530

def block531 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code531,rows531,rfl,complete531⟩

def entry531 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block531 (text := code531) rfl size531 checked531

def block532 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code532,rows532,rfl,complete532⟩

def entry532 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block532 (text := code532) rfl size532 checked532

def block533 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code533,rows533,rfl,complete533⟩

def entry533 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block533 (text := code533) rfl size533 checked533

def block534 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code534,rows534,rfl,complete534⟩

def entry534 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block534 (text := code534) rfl size534 checked534

def block535 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code535,rows535,rfl,complete535⟩

def entry535 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block535 (text := code535) rfl size535 checked535

def block536 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code536,rows536,rfl,complete536⟩

def entry536 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block536 (text := code536) rfl size536 checked536

def block537 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code537,rows537,rfl,complete537⟩

def entry537 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block537 (text := code537) rfl size537 checked537

def block538 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code538,rows538,rfl,complete538⟩

def entry538 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block538 (text := code538) rfl size538 checked538

def block539 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code539,rows539,rfl,complete539⟩

def entry539 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block539 (text := code539) rfl size539 checked539

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry528 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry529 ⟨i.val-26,by omega⟩
        · exact entry530 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry531 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry532 ⟨i.val-104,by omega⟩
        · exact entry533 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry534 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry535 ⟨i.val-182,by omega⟩
        · exact entry536 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry537 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry538 ⟨i.val-260,by omega⟩
        · exact entry539 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G044
