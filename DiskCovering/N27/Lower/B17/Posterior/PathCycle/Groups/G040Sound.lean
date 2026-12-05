module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G040Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G040

def block480 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code480,rows480,rfl,complete480⟩

def entry480 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block480 (text := code480) rfl size480 checked480

def block481 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code481,rows481,rfl,complete481⟩

def entry481 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block481 (text := code481) rfl size481 checked481

def block482 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code482,rows482,rfl,complete482⟩

def entry482 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block482 (text := code482) rfl size482 checked482

def block483 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code483,rows483,rfl,complete483⟩

def entry483 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block483 (text := code483) rfl size483 checked483

def block484 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code484,rows484,rfl,complete484⟩

def entry484 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block484 (text := code484) rfl size484 checked484

def block485 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code485,rows485,rfl,complete485⟩

def entry485 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block485 (text := code485) rfl size485 checked485

def block486 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code486,rows486,rfl,complete486⟩

def entry486 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block486 (text := code486) rfl size486 checked486

def block487 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code487,rows487,rfl,complete487⟩

def entry487 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block487 (text := code487) rfl size487 checked487

def block488 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code488,rows488,rfl,complete488⟩

def entry488 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block488 (text := code488) rfl size488 checked488

def block489 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code489,rows489,rfl,complete489⟩

def entry489 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block489 (text := code489) rfl size489 checked489

def block490 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code490,rows490,rfl,complete490⟩

def entry490 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block490 (text := code490) rfl size490 checked490

def block491 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code491,rows491,rfl,complete491⟩

def entry491 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block491 (text := code491) rfl size491 checked491

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry480 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry481 ⟨i.val-26,by omega⟩
        · exact entry482 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry483 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry484 ⟨i.val-104,by omega⟩
        · exact entry485 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry486 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry487 ⟨i.val-182,by omega⟩
        · exact entry488 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry489 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry490 ⟨i.val-260,by omega⟩
        · exact entry491 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G040
