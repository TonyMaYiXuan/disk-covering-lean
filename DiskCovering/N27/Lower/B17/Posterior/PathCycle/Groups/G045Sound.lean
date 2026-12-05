module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G045Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G045

def block540 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code540,rows540,rfl,complete540⟩

def entry540 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block540 (text := code540) rfl size540 checked540

def block541 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code541,rows541,rfl,complete541⟩

def entry541 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block541 (text := code541) rfl size541 checked541

def block542 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code542,rows542,rfl,complete542⟩

def entry542 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block542 (text := code542) rfl size542 checked542

def block543 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code543,rows543,rfl,complete543⟩

def entry543 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block543 (text := code543) rfl size543 checked543

def block544 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code544,rows544,rfl,complete544⟩

def entry544 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block544 (text := code544) rfl size544 checked544

def block545 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code545,rows545,rfl,complete545⟩

def entry545 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block545 (text := code545) rfl size545 checked545

def block546 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code546,rows546,rfl,complete546⟩

def entry546 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block546 (text := code546) rfl size546 checked546

def block547 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code547,rows547,rfl,complete547⟩

def entry547 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block547 (text := code547) rfl size547 checked547

def block548 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code548,rows548,rfl,complete548⟩

def entry548 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block548 (text := code548) rfl size548 checked548

def block549 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code549,rows549,rfl,complete549⟩

def entry549 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block549 (text := code549) rfl size549 checked549

def block550 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code550,rows550,rfl,complete550⟩

def entry550 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block550 (text := code550) rfl size550 checked550

def block551 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code551,rows551,rfl,complete551⟩

def entry551 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block551 (text := code551) rfl size551 checked551

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry540 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry541 ⟨i.val-26,by omega⟩
        · exact entry542 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry543 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry544 ⟨i.val-104,by omega⟩
        · exact entry545 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry546 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry547 ⟨i.val-182,by omega⟩
        · exact entry548 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry549 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry550 ⟨i.val-260,by omega⟩
        · exact entry551 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G045
