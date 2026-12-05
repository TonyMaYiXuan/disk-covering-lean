module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G017Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G017

def block204 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code204,rows204,rfl,complete204⟩

def entry204 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block204 (text := code204) rfl size204 checked204

def block205 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code205,rows205,rfl,complete205⟩

def entry205 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block205 (text := code205) rfl size205 checked205

def block206 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code206,rows206,rfl,complete206⟩

def entry206 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block206 (text := code206) rfl size206 checked206

def block207 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code207,rows207,rfl,complete207⟩

def entry207 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block207 (text := code207) rfl size207 checked207

def block208 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code208,rows208,rfl,complete208⟩

def entry208 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block208 (text := code208) rfl size208 checked208

def block209 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code209,rows209,rfl,complete209⟩

def entry209 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block209 (text := code209) rfl size209 checked209

def block210 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code210,rows210,rfl,complete210⟩

def entry210 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block210 (text := code210) rfl size210 checked210

def block211 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code211,rows211,rfl,complete211⟩

def entry211 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block211 (text := code211) rfl size211 checked211

def block212 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code212,rows212,rfl,complete212⟩

def entry212 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block212 (text := code212) rfl size212 checked212

def block213 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code213,rows213,rfl,complete213⟩

def entry213 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block213 (text := code213) rfl size213 checked213

def block214 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code214,rows214,rfl,complete214⟩

def entry214 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block214 (text := code214) rfl size214 checked214

def block215 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code215,rows215,rfl,complete215⟩

def entry215 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block215 (text := code215) rfl size215 checked215

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry204 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry205 ⟨i.val-26,by omega⟩
        · exact entry206 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry207 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry208 ⟨i.val-104,by omega⟩
        · exact entry209 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry210 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry211 ⟨i.val-182,by omega⟩
        · exact entry212 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry213 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry214 ⟨i.val-260,by omega⟩
        · exact entry215 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G017
