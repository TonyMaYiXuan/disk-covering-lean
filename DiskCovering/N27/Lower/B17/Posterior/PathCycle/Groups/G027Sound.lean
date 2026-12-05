module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G027Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G027

def block324 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code324,rows324,rfl,complete324⟩

def entry324 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block324 (text := code324) rfl size324 checked324

def block325 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code325,rows325,rfl,complete325⟩

def entry325 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block325 (text := code325) rfl size325 checked325

def block326 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code326,rows326,rfl,complete326⟩

def entry326 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block326 (text := code326) rfl size326 checked326

def block327 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code327,rows327,rfl,complete327⟩

def entry327 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block327 (text := code327) rfl size327 checked327

def block328 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code328,rows328,rfl,complete328⟩

def entry328 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block328 (text := code328) rfl size328 checked328

def block329 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code329,rows329,rfl,complete329⟩

def entry329 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block329 (text := code329) rfl size329 checked329

def block330 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code330,rows330,rfl,complete330⟩

def entry330 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block330 (text := code330) rfl size330 checked330

def block331 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code331,rows331,rfl,complete331⟩

def entry331 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block331 (text := code331) rfl size331 checked331

def block332 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code332,rows332,rfl,complete332⟩

def entry332 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block332 (text := code332) rfl size332 checked332

def block333 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code333,rows333,rfl,complete333⟩

def entry333 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block333 (text := code333) rfl size333 checked333

def block334 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code334,rows334,rfl,complete334⟩

def entry334 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block334 (text := code334) rfl size334 checked334

def block335 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code335,rows335,rfl,complete335⟩

def entry335 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block335 (text := code335) rfl size335 checked335

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry324 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry325 ⟨i.val-26,by omega⟩
        · exact entry326 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry327 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry328 ⟨i.val-104,by omega⟩
        · exact entry329 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry330 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry331 ⟨i.val-182,by omega⟩
        · exact entry332 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry333 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry334 ⟨i.val-260,by omega⟩
        · exact entry335 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G027
