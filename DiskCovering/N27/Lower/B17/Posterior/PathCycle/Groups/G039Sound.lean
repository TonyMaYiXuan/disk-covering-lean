module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G039Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G039

def block468 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code468,rows468,rfl,complete468⟩

def entry468 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block468 (text := code468) rfl size468 checked468

def block469 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code469,rows469,rfl,complete469⟩

def entry469 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block469 (text := code469) rfl size469 checked469

def block470 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code470,rows470,rfl,complete470⟩

def entry470 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block470 (text := code470) rfl size470 checked470

def block471 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code471,rows471,rfl,complete471⟩

def entry471 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block471 (text := code471) rfl size471 checked471

def block472 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code472,rows472,rfl,complete472⟩

def entry472 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block472 (text := code472) rfl size472 checked472

def block473 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code473,rows473,rfl,complete473⟩

def entry473 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block473 (text := code473) rfl size473 checked473

def block474 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code474,rows474,rfl,complete474⟩

def entry474 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block474 (text := code474) rfl size474 checked474

def block475 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code475,rows475,rfl,complete475⟩

def entry475 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block475 (text := code475) rfl size475 checked475

def block476 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code476,rows476,rfl,complete476⟩

def entry476 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block476 (text := code476) rfl size476 checked476

def block477 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code477,rows477,rfl,complete477⟩

def entry477 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block477 (text := code477) rfl size477 checked477

def block478 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code478,rows478,rfl,complete478⟩

def entry478 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block478 (text := code478) rfl size478 checked478

def block479 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code479,rows479,rfl,complete479⟩

def entry479 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block479 (text := code479) rfl size479 checked479

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry468 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry469 ⟨i.val-26,by omega⟩
        · exact entry470 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry471 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry472 ⟨i.val-104,by omega⟩
        · exact entry473 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry474 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry475 ⟨i.val-182,by omega⟩
        · exact entry476 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry477 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry478 ⟨i.val-260,by omega⟩
        · exact entry479 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G039
