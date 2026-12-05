module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G029Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G029

def block348 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code348,rows348,rfl,complete348⟩

def entry348 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block348 (text := code348) rfl size348 checked348

def block349 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code349,rows349,rfl,complete349⟩

def entry349 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block349 (text := code349) rfl size349 checked349

def block350 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code350,rows350,rfl,complete350⟩

def entry350 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block350 (text := code350) rfl size350 checked350

def block351 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code351,rows351,rfl,complete351⟩

def entry351 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block351 (text := code351) rfl size351 checked351

def block352 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code352,rows352,rfl,complete352⟩

def entry352 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block352 (text := code352) rfl size352 checked352

def block353 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code353,rows353,rfl,complete353⟩

def entry353 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block353 (text := code353) rfl size353 checked353

def block354 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code354,rows354,rfl,complete354⟩

def entry354 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block354 (text := code354) rfl size354 checked354

def block355 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code355,rows355,rfl,complete355⟩

def entry355 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block355 (text := code355) rfl size355 checked355

def block356 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code356,rows356,rfl,complete356⟩

def entry356 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block356 (text := code356) rfl size356 checked356

def block357 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code357,rows357,rfl,complete357⟩

def entry357 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block357 (text := code357) rfl size357 checked357

def block358 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code358,rows358,rfl,complete358⟩

def entry358 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block358 (text := code358) rfl size358 checked358

def block359 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code359,rows359,rfl,complete359⟩

def entry359 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block359 (text := code359) rfl size359 checked359

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry348 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry349 ⟨i.val-26,by omega⟩
        · exact entry350 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry351 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry352 ⟨i.val-104,by omega⟩
        · exact entry353 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry354 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry355 ⟨i.val-182,by omega⟩
        · exact entry356 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry357 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry358 ⟨i.val-260,by omega⟩
        · exact entry359 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G029
