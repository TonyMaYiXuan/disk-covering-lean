module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G031Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G031

def block372 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code372,rows372,rfl,complete372⟩

def entry372 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block372 (text := code372) rfl size372 checked372

def block373 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code373,rows373,rfl,complete373⟩

def entry373 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block373 (text := code373) rfl size373 checked373

def block374 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code374,rows374,rfl,complete374⟩

def entry374 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block374 (text := code374) rfl size374 checked374

def block375 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code375,rows375,rfl,complete375⟩

def entry375 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block375 (text := code375) rfl size375 checked375

def block376 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code376,rows376,rfl,complete376⟩

def entry376 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block376 (text := code376) rfl size376 checked376

def block377 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code377,rows377,rfl,complete377⟩

def entry377 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block377 (text := code377) rfl size377 checked377

def block378 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code378,rows378,rfl,complete378⟩

def entry378 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block378 (text := code378) rfl size378 checked378

def block379 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code379,rows379,rfl,complete379⟩

def entry379 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block379 (text := code379) rfl size379 checked379

def block380 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code380,rows380,rfl,complete380⟩

def entry380 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block380 (text := code380) rfl size380 checked380

def block381 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code381,rows381,rfl,complete381⟩

def entry381 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block381 (text := code381) rfl size381 checked381

def block382 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code382,rows382,rfl,complete382⟩

def entry382 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block382 (text := code382) rfl size382 checked382

def block383 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code383,rows383,rfl,complete383⟩

def entry383 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block383 (text := code383) rfl size383 checked383

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry372 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry373 ⟨i.val-26,by omega⟩
        · exact entry374 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry375 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry376 ⟨i.val-104,by omega⟩
        · exact entry377 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry378 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry379 ⟨i.val-182,by omega⟩
        · exact entry380 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry381 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry382 ⟨i.val-260,by omega⟩
        · exact entry383 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G031
