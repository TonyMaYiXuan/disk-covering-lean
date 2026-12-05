module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G046Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G046

def block552 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code552,rows552,rfl,complete552⟩

def entry552 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block552 (text := code552) rfl size552 checked552

def block553 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code553,rows553,rfl,complete553⟩

def entry553 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block553 (text := code553) rfl size553 checked553

def block554 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code554,rows554,rfl,complete554⟩

def entry554 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block554 (text := code554) rfl size554 checked554

def block555 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code555,rows555,rfl,complete555⟩

def entry555 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block555 (text := code555) rfl size555 checked555

def block556 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code556,rows556,rfl,complete556⟩

def entry556 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block556 (text := code556) rfl size556 checked556

def block557 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code557,rows557,rfl,complete557⟩

def entry557 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block557 (text := code557) rfl size557 checked557

def block558 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code558,rows558,rfl,complete558⟩

def entry558 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block558 (text := code558) rfl size558 checked558

def block559 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code559,rows559,rfl,complete559⟩

def entry559 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block559 (text := code559) rfl size559 checked559

def block560 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code560,rows560,rfl,complete560⟩

def entry560 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block560 (text := code560) rfl size560 checked560

def block561 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code561,rows561,rfl,complete561⟩

def entry561 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block561 (text := code561) rfl size561 checked561

def block562 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code562,rows562,rfl,complete562⟩

def entry562 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block562 (text := code562) rfl size562 checked562

def block563 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code563,rows563,rfl,complete563⟩

def entry563 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block563 (text := code563) rfl size563 checked563

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry552 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry553 ⟨i.val-26,by omega⟩
        · exact entry554 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry555 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry556 ⟨i.val-104,by omega⟩
        · exact entry557 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry558 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry559 ⟨i.val-182,by omega⟩
        · exact entry560 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry561 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry562 ⟨i.val-260,by omega⟩
        · exact entry563 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G046
