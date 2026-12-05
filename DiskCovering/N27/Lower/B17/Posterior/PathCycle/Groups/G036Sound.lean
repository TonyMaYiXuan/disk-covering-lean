module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G036Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G036

def block432 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code432,rows432,rfl,complete432⟩

def entry432 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block432 (text := code432) rfl size432 checked432

def block433 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code433,rows433,rfl,complete433⟩

def entry433 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block433 (text := code433) rfl size433 checked433

def block434 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code434,rows434,rfl,complete434⟩

def entry434 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block434 (text := code434) rfl size434 checked434

def block435 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code435,rows435,rfl,complete435⟩

def entry435 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block435 (text := code435) rfl size435 checked435

def block436 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code436,rows436,rfl,complete436⟩

def entry436 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block436 (text := code436) rfl size436 checked436

def block437 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code437,rows437,rfl,complete437⟩

def entry437 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block437 (text := code437) rfl size437 checked437

def block438 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code438,rows438,rfl,complete438⟩

def entry438 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block438 (text := code438) rfl size438 checked438

def block439 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code439,rows439,rfl,complete439⟩

def entry439 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block439 (text := code439) rfl size439 checked439

def block440 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code440,rows440,rfl,complete440⟩

def entry440 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block440 (text := code440) rfl size440 checked440

def block441 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code441,rows441,rfl,complete441⟩

def entry441 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block441 (text := code441) rfl size441 checked441

def block442 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code442,rows442,rfl,complete442⟩

def entry442 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block442 (text := code442) rfl size442 checked442

def block443 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code443,rows443,rfl,complete443⟩

def entry443 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block443 (text := code443) rfl size443 checked443

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry432 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry433 ⟨i.val-26,by omega⟩
        · exact entry434 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry435 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry436 ⟨i.val-104,by omega⟩
        · exact entry437 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry438 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry439 ⟨i.val-182,by omega⟩
        · exact entry440 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry441 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry442 ⟨i.val-260,by omega⟩
        · exact entry443 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G036
