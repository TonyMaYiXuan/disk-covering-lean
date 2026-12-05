module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G022Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G022

def block264 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code264,rows264,rfl,complete264⟩

def entry264 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block264 (text := code264) rfl size264 checked264

def block265 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code265,rows265,rfl,complete265⟩

def entry265 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block265 (text := code265) rfl size265 checked265

def block266 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code266,rows266,rfl,complete266⟩

def entry266 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block266 (text := code266) rfl size266 checked266

def block267 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code267,rows267,rfl,complete267⟩

def entry267 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block267 (text := code267) rfl size267 checked267

def block268 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code268,rows268,rfl,complete268⟩

def entry268 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block268 (text := code268) rfl size268 checked268

def block269 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code269,rows269,rfl,complete269⟩

def entry269 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block269 (text := code269) rfl size269 checked269

def block270 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code270,rows270,rfl,complete270⟩

def entry270 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block270 (text := code270) rfl size270 checked270

def block271 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code271,rows271,rfl,complete271⟩

def entry271 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block271 (text := code271) rfl size271 checked271

def block272 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code272,rows272,rfl,complete272⟩

def entry272 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block272 (text := code272) rfl size272 checked272

def block273 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code273,rows273,rfl,complete273⟩

def entry273 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block273 (text := code273) rfl size273 checked273

def block274 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code274,rows274,rfl,complete274⟩

def entry274 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block274 (text := code274) rfl size274 checked274

def block275 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code275,rows275,rfl,complete275⟩

def entry275 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block275 (text := code275) rfl size275 checked275

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry264 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry265 ⟨i.val-26,by omega⟩
        · exact entry266 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry267 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry268 ⟨i.val-104,by omega⟩
        · exact entry269 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry270 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry271 ⟨i.val-182,by omega⟩
        · exact entry272 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry273 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry274 ⟨i.val-260,by omega⟩
        · exact entry275 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G022
