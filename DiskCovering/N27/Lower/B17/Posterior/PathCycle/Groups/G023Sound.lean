module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G023Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G023

def block276 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code276,rows276,rfl,complete276⟩

def entry276 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block276 (text := code276) rfl size276 checked276

def block277 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code277,rows277,rfl,complete277⟩

def entry277 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block277 (text := code277) rfl size277 checked277

def block278 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code278,rows278,rfl,complete278⟩

def entry278 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block278 (text := code278) rfl size278 checked278

def block279 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code279,rows279,rfl,complete279⟩

def entry279 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block279 (text := code279) rfl size279 checked279

def block280 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code280,rows280,rfl,complete280⟩

def entry280 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block280 (text := code280) rfl size280 checked280

def block281 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code281,rows281,rfl,complete281⟩

def entry281 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block281 (text := code281) rfl size281 checked281

def block282 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code282,rows282,rfl,complete282⟩

def entry282 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block282 (text := code282) rfl size282 checked282

def block283 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code283,rows283,rfl,complete283⟩

def entry283 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block283 (text := code283) rfl size283 checked283

def block284 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code284,rows284,rfl,complete284⟩

def entry284 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block284 (text := code284) rfl size284 checked284

def block285 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code285,rows285,rfl,complete285⟩

def entry285 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block285 (text := code285) rfl size285 checked285

def block286 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code286,rows286,rfl,complete286⟩

def entry286 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block286 (text := code286) rfl size286 checked286

def block287 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code287,rows287,rfl,complete287⟩

def entry287 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block287 (text := code287) rfl size287 checked287

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry276 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry277 ⟨i.val-26,by omega⟩
        · exact entry278 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry279 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry280 ⟨i.val-104,by omega⟩
        · exact entry281 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry282 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry283 ⟨i.val-182,by omega⟩
        · exact entry284 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry285 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry286 ⟨i.val-260,by omega⟩
        · exact entry287 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G023
