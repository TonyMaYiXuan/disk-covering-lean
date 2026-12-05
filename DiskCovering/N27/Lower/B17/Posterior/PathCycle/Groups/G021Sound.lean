module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G021Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G021

def block252 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code252,rows252,rfl,complete252⟩

def entry252 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block252 (text := code252) rfl size252 checked252

def block253 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code253,rows253,rfl,complete253⟩

def entry253 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block253 (text := code253) rfl size253 checked253

def block254 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code254,rows254,rfl,complete254⟩

def entry254 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block254 (text := code254) rfl size254 checked254

def block255 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code255,rows255,rfl,complete255⟩

def entry255 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block255 (text := code255) rfl size255 checked255

def block256 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code256,rows256,rfl,complete256⟩

def entry256 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block256 (text := code256) rfl size256 checked256

def block257 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code257,rows257,rfl,complete257⟩

def entry257 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block257 (text := code257) rfl size257 checked257

def block258 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code258,rows258,rfl,complete258⟩

def entry258 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block258 (text := code258) rfl size258 checked258

def block259 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code259,rows259,rfl,complete259⟩

def entry259 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block259 (text := code259) rfl size259 checked259

def block260 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code260,rows260,rfl,complete260⟩

def entry260 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block260 (text := code260) rfl size260 checked260

def block261 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code261,rows261,rfl,complete261⟩

def entry261 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block261 (text := code261) rfl size261 checked261

def block262 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code262,rows262,rfl,complete262⟩

def entry262 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block262 (text := code262) rfl size262 checked262

def block263 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code263,rows263,rfl,complete263⟩

def entry263 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block263 (text := code263) rfl size263 checked263

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry252 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry253 ⟨i.val-26,by omega⟩
        · exact entry254 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry255 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry256 ⟨i.val-104,by omega⟩
        · exact entry257 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry258 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry259 ⟨i.val-182,by omega⟩
        · exact entry260 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry261 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry262 ⟨i.val-260,by omega⟩
        · exact entry263 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G021
