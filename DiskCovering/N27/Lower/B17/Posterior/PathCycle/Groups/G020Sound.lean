module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G020Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G020

def block240 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code240,rows240,rfl,complete240⟩

def entry240 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block240 (text := code240) rfl size240 checked240

def block241 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code241,rows241,rfl,complete241⟩

def entry241 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block241 (text := code241) rfl size241 checked241

def block242 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code242,rows242,rfl,complete242⟩

def entry242 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block242 (text := code242) rfl size242 checked242

def block243 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code243,rows243,rfl,complete243⟩

def entry243 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block243 (text := code243) rfl size243 checked243

def block244 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code244,rows244,rfl,complete244⟩

def entry244 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block244 (text := code244) rfl size244 checked244

def block245 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code245,rows245,rfl,complete245⟩

def entry245 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block245 (text := code245) rfl size245 checked245

def block246 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code246,rows246,rfl,complete246⟩

def entry246 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block246 (text := code246) rfl size246 checked246

def block247 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code247,rows247,rfl,complete247⟩

def entry247 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block247 (text := code247) rfl size247 checked247

def block248 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code248,rows248,rfl,complete248⟩

def entry248 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block248 (text := code248) rfl size248 checked248

def block249 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code249,rows249,rfl,complete249⟩

def entry249 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block249 (text := code249) rfl size249 checked249

def block250 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code250,rows250,rfl,complete250⟩

def entry250 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block250 (text := code250) rfl size250 checked250

def block251 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code251,rows251,rfl,complete251⟩

def entry251 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block251 (text := code251) rfl size251 checked251

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry240 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry241 ⟨i.val-26,by omega⟩
        · exact entry242 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry243 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry244 ⟨i.val-104,by omega⟩
        · exact entry245 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry246 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry247 ⟨i.val-182,by omega⟩
        · exact entry248 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry249 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry250 ⟨i.val-260,by omega⟩
        · exact entry251 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G020
