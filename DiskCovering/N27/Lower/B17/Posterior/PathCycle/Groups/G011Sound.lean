module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G011Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G011

def block132 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code132,rows132,rfl,complete132⟩

def entry132 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block132 (text := code132) rfl size132 checked132

def block133 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code133,rows133,rfl,complete133⟩

def entry133 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block133 (text := code133) rfl size133 checked133

def block134 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code134,rows134,rfl,complete134⟩

def entry134 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block134 (text := code134) rfl size134 checked134

def block135 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code135,rows135,rfl,complete135⟩

def entry135 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block135 (text := code135) rfl size135 checked135

def block136 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code136,rows136,rfl,complete136⟩

def entry136 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block136 (text := code136) rfl size136 checked136

def block137 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code137,rows137,rfl,complete137⟩

def entry137 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block137 (text := code137) rfl size137 checked137

def block138 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code138,rows138,rfl,complete138⟩

def entry138 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block138 (text := code138) rfl size138 checked138

def block139 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code139,rows139,rfl,complete139⟩

def entry139 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block139 (text := code139) rfl size139 checked139

def block140 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code140,rows140,rfl,complete140⟩

def entry140 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block140 (text := code140) rfl size140 checked140

def block141 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code141,rows141,rfl,complete141⟩

def entry141 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block141 (text := code141) rfl size141 checked141

def block142 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code142,rows142,rfl,complete142⟩

def entry142 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block142 (text := code142) rfl size142 checked142

def block143 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code143,rows143,rfl,complete143⟩

def entry143 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block143 (text := code143) rfl size143 checked143

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry132 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry133 ⟨i.val-26,by omega⟩
        · exact entry134 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry135 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry136 ⟨i.val-104,by omega⟩
        · exact entry137 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry138 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry139 ⟨i.val-182,by omega⟩
        · exact entry140 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry141 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry142 ⟨i.val-260,by omega⟩
        · exact entry143 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G011
