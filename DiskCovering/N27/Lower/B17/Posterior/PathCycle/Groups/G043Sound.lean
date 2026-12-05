module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G043Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G043

def block516 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code516,rows516,rfl,complete516⟩

def entry516 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block516 (text := code516) rfl size516 checked516

def block517 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code517,rows517,rfl,complete517⟩

def entry517 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block517 (text := code517) rfl size517 checked517

def block518 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code518,rows518,rfl,complete518⟩

def entry518 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block518 (text := code518) rfl size518 checked518

def block519 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code519,rows519,rfl,complete519⟩

def entry519 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block519 (text := code519) rfl size519 checked519

def block520 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code520,rows520,rfl,complete520⟩

def entry520 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block520 (text := code520) rfl size520 checked520

def block521 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code521,rows521,rfl,complete521⟩

def entry521 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block521 (text := code521) rfl size521 checked521

def block522 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code522,rows522,rfl,complete522⟩

def entry522 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block522 (text := code522) rfl size522 checked522

def block523 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code523,rows523,rfl,complete523⟩

def entry523 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block523 (text := code523) rfl size523 checked523

def block524 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code524,rows524,rfl,complete524⟩

def entry524 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block524 (text := code524) rfl size524 checked524

def block525 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code525,rows525,rfl,complete525⟩

def entry525 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block525 (text := code525) rfl size525 checked525

def block526 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code526,rows526,rfl,complete526⟩

def entry526 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block526 (text := code526) rfl size526 checked526

def block527 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code527,rows527,rfl,complete527⟩

def entry527 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block527 (text := code527) rfl size527 checked527

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry516 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry517 ⟨i.val-26,by omega⟩
        · exact entry518 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry519 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry520 ⟨i.val-104,by omega⟩
        · exact entry521 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry522 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry523 ⟨i.val-182,by omega⟩
        · exact entry524 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry525 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry526 ⟨i.val-260,by omega⟩
        · exact entry527 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G043
