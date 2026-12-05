module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G042Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G042

def block504 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code504,rows504,rfl,complete504⟩

def entry504 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block504 (text := code504) rfl size504 checked504

def block505 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code505,rows505,rfl,complete505⟩

def entry505 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block505 (text := code505) rfl size505 checked505

def block506 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code506,rows506,rfl,complete506⟩

def entry506 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block506 (text := code506) rfl size506 checked506

def block507 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code507,rows507,rfl,complete507⟩

def entry507 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block507 (text := code507) rfl size507 checked507

def block508 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code508,rows508,rfl,complete508⟩

def entry508 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block508 (text := code508) rfl size508 checked508

def block509 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code509,rows509,rfl,complete509⟩

def entry509 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block509 (text := code509) rfl size509 checked509

def block510 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code510,rows510,rfl,complete510⟩

def entry510 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block510 (text := code510) rfl size510 checked510

def block511 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code511,rows511,rfl,complete511⟩

def entry511 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block511 (text := code511) rfl size511 checked511

def block512 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code512,rows512,rfl,complete512⟩

def entry512 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block512 (text := code512) rfl size512 checked512

def block513 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code513,rows513,rfl,complete513⟩

def entry513 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block513 (text := code513) rfl size513 checked513

def block514 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code514,rows514,rfl,complete514⟩

def entry514 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block514 (text := code514) rfl size514 checked514

def block515 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code515,rows515,rfl,complete515⟩

def entry515 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block515 (text := code515) rfl size515 checked515

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry504 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry505 ⟨i.val-26,by omega⟩
        · exact entry506 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry507 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry508 ⟨i.val-104,by omega⟩
        · exact entry509 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry510 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry511 ⟨i.val-182,by omega⟩
        · exact entry512 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry513 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry514 ⟨i.val-260,by omega⟩
        · exact entry515 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G042
