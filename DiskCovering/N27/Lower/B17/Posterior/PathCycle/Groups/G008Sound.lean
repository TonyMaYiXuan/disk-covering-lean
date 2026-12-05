module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G008Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G008

def block096 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code096,rows096,rfl,complete096⟩

def entry096 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block096 (text := code096) rfl size096 checked096

def block097 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code097,rows097,rfl,complete097⟩

def entry097 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block097 (text := code097) rfl size097 checked097

def block098 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code098,rows098,rfl,complete098⟩

def entry098 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block098 (text := code098) rfl size098 checked098

def block099 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code099,rows099,rfl,complete099⟩

def entry099 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block099 (text := code099) rfl size099 checked099

def block100 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code100,rows100,rfl,complete100⟩

def entry100 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block100 (text := code100) rfl size100 checked100

def block101 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code101,rows101,rfl,complete101⟩

def entry101 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block101 (text := code101) rfl size101 checked101

def block102 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code102,rows102,rfl,complete102⟩

def entry102 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block102 (text := code102) rfl size102 checked102

def block103 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code103,rows103,rfl,complete103⟩

def entry103 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block103 (text := code103) rfl size103 checked103

def block104 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code104,rows104,rfl,complete104⟩

def entry104 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block104 (text := code104) rfl size104 checked104

def block105 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code105,rows105,rfl,complete105⟩

def entry105 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block105 (text := code105) rfl size105 checked105

def block106 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code106,rows106,rfl,complete106⟩

def entry106 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block106 (text := code106) rfl size106 checked106

def block107 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code107,rows107,rfl,complete107⟩

def entry107 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block107 (text := code107) rfl size107 checked107

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry096 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry097 ⟨i.val-26,by omega⟩
        · exact entry098 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry099 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry100 ⟨i.val-104,by omega⟩
        · exact entry101 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry102 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry103 ⟨i.val-182,by omega⟩
        · exact entry104 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry105 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry106 ⟨i.val-260,by omega⟩
        · exact entry107 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G008
