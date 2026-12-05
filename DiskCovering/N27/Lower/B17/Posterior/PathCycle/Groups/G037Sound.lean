module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G037Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G037

def block444 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code444,rows444,rfl,complete444⟩

def entry444 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block444 (text := code444) rfl size444 checked444

def block445 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code445,rows445,rfl,complete445⟩

def entry445 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block445 (text := code445) rfl size445 checked445

def block446 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code446,rows446,rfl,complete446⟩

def entry446 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block446 (text := code446) rfl size446 checked446

def block447 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code447,rows447,rfl,complete447⟩

def entry447 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block447 (text := code447) rfl size447 checked447

def block448 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code448,rows448,rfl,complete448⟩

def entry448 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block448 (text := code448) rfl size448 checked448

def block449 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code449,rows449,rfl,complete449⟩

def entry449 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block449 (text := code449) rfl size449 checked449

def block450 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code450,rows450,rfl,complete450⟩

def entry450 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block450 (text := code450) rfl size450 checked450

def block451 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code451,rows451,rfl,complete451⟩

def entry451 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block451 (text := code451) rfl size451 checked451

def block452 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code452,rows452,rfl,complete452⟩

def entry452 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block452 (text := code452) rfl size452 checked452

def block453 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code453,rows453,rfl,complete453⟩

def entry453 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block453 (text := code453) rfl size453 checked453

def block454 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code454,rows454,rfl,complete454⟩

def entry454 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block454 (text := code454) rfl size454 checked454

def block455 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code455,rows455,rfl,complete455⟩

def entry455 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block455 (text := code455) rfl size455 checked455

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry444 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry445 ⟨i.val-26,by omega⟩
        · exact entry446 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry447 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry448 ⟨i.val-104,by omega⟩
        · exact entry449 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry450 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry451 ⟨i.val-182,by omega⟩
        · exact entry452 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry453 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry454 ⟨i.val-260,by omega⟩
        · exact entry455 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G037
