module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G028Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G028

def block336 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code336,rows336,rfl,complete336⟩

def entry336 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block336 (text := code336) rfl size336 checked336

def block337 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code337,rows337,rfl,complete337⟩

def entry337 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block337 (text := code337) rfl size337 checked337

def block338 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code338,rows338,rfl,complete338⟩

def entry338 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block338 (text := code338) rfl size338 checked338

def block339 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code339,rows339,rfl,complete339⟩

def entry339 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block339 (text := code339) rfl size339 checked339

def block340 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code340,rows340,rfl,complete340⟩

def entry340 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block340 (text := code340) rfl size340 checked340

def block341 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code341,rows341,rfl,complete341⟩

def entry341 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block341 (text := code341) rfl size341 checked341

def block342 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code342,rows342,rfl,complete342⟩

def entry342 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block342 (text := code342) rfl size342 checked342

def block343 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code343,rows343,rfl,complete343⟩

def entry343 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block343 (text := code343) rfl size343 checked343

def block344 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code344,rows344,rfl,complete344⟩

def entry344 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block344 (text := code344) rfl size344 checked344

def block345 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code345,rows345,rfl,complete345⟩

def entry345 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block345 (text := code345) rfl size345 checked345

def block346 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code346,rows346,rfl,complete346⟩

def entry346 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block346 (text := code346) rfl size346 checked346

def block347 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code347,rows347,rfl,complete347⟩

def entry347 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block347 (text := code347) rfl size347 checked347

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry336 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry337 ⟨i.val-26,by omega⟩
        · exact entry338 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry339 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry340 ⟨i.val-104,by omega⟩
        · exact entry341 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry342 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry343 ⟨i.val-182,by omega⟩
        · exact entry344 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry345 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry346 ⟨i.val-260,by omega⟩
        · exact entry347 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G028
