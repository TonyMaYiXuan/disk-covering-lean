module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G047Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G047

def block564 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code564,rows564,rfl,complete564⟩

def entry564 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block564 (text := code564) rfl size564 checked564

def block565 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code565,rows565,rfl,complete565⟩

def entry565 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block565 (text := code565) rfl size565 checked565

def block566 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code566,rows566,rfl,complete566⟩

def entry566 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block566 (text := code566) rfl size566 checked566

def block567 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code567,rows567,rfl,complete567⟩

def entry567 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block567 (text := code567) rfl size567 checked567

def block568 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code568,rows568,rfl,complete568⟩

def entry568 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block568 (text := code568) rfl size568 checked568

def block569 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code569,rows569,rfl,complete569⟩

def entry569 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block569 (text := code569) rfl size569 checked569

def block570 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code570,rows570,rfl,complete570⟩

def entry570 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block570 (text := code570) rfl size570 checked570

def block571 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code571,rows571,rfl,complete571⟩

def entry571 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block571 (text := code571) rfl size571 checked571

def block572 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code572,rows572,rfl,complete572⟩

def entry572 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block572 (text := code572) rfl size572 checked572

def block573 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code573,rows573,rfl,complete573⟩

def entry573 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block573 (text := code573) rfl size573 checked573

def block574 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code574,rows574,rfl,complete574⟩

def entry574 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block574 (text := code574) rfl size574 checked574

def block575 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code575,rows575,rfl,complete575⟩

def entry575 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block575 (text := code575) rfl size575 checked575

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry564 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry565 ⟨i.val-26,by omega⟩
        · exact entry566 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry567 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry568 ⟨i.val-104,by omega⟩
        · exact entry569 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry570 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry571 ⟨i.val-182,by omega⟩
        · exact entry572 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry573 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry574 ⟨i.val-260,by omega⟩
        · exact entry575 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G047
