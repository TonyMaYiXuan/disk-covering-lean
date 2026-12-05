module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G005Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G005

def block060 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code060,rows060,rfl,complete060⟩

def entry060 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block060 (text := code060) rfl size060 checked060

def block061 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code061,rows061,rfl,complete061⟩

def entry061 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block061 (text := code061) rfl size061 checked061

def block062 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code062,rows062,rfl,complete062⟩

def entry062 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block062 (text := code062) rfl size062 checked062

def block063 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code063,rows063,rfl,complete063⟩

def entry063 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block063 (text := code063) rfl size063 checked063

def block064 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code064,rows064,rfl,complete064⟩

def entry064 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block064 (text := code064) rfl size064 checked064

def block065 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code065,rows065,rfl,complete065⟩

def entry065 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block065 (text := code065) rfl size065 checked065

def block066 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code066,rows066,rfl,complete066⟩

def entry066 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block066 (text := code066) rfl size066 checked066

def block067 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code067,rows067,rfl,complete067⟩

def entry067 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block067 (text := code067) rfl size067 checked067

def block068 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code068,rows068,rfl,complete068⟩

def entry068 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block068 (text := code068) rfl size068 checked068

def block069 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code069,rows069,rfl,complete069⟩

def entry069 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block069 (text := code069) rfl size069 checked069

def block070 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code070,rows070,rfl,complete070⟩

def entry070 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block070 (text := code070) rfl size070 checked070

def block071 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code071,rows071,rfl,complete071⟩

def entry071 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block071 (text := code071) rfl size071 checked071

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry060 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry061 ⟨i.val-26,by omega⟩
        · exact entry062 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry063 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry064 ⟨i.val-104,by omega⟩
        · exact entry065 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry066 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry067 ⟨i.val-182,by omega⟩
        · exact entry068 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry069 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry070 ⟨i.val-260,by omega⟩
        · exact entry071 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G005
