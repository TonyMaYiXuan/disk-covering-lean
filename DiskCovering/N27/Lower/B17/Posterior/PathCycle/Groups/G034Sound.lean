module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G034Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G034

def block408 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code408,rows408,rfl,complete408⟩

def entry408 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block408 (text := code408) rfl size408 checked408

def block409 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code409,rows409,rfl,complete409⟩

def entry409 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block409 (text := code409) rfl size409 checked409

def block410 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code410,rows410,rfl,complete410⟩

def entry410 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block410 (text := code410) rfl size410 checked410

def block411 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code411,rows411,rfl,complete411⟩

def entry411 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block411 (text := code411) rfl size411 checked411

def block412 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code412,rows412,rfl,complete412⟩

def entry412 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block412 (text := code412) rfl size412 checked412

def block413 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code413,rows413,rfl,complete413⟩

def entry413 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block413 (text := code413) rfl size413 checked413

def block414 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code414,rows414,rfl,complete414⟩

def entry414 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block414 (text := code414) rfl size414 checked414

def block415 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code415,rows415,rfl,complete415⟩

def entry415 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block415 (text := code415) rfl size415 checked415

def block416 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code416,rows416,rfl,complete416⟩

def entry416 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block416 (text := code416) rfl size416 checked416

def block417 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code417,rows417,rfl,complete417⟩

def entry417 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block417 (text := code417) rfl size417 checked417

def block418 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code418,rows418,rfl,complete418⟩

def entry418 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block418 (text := code418) rfl size418 checked418

def block419 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code419,rows419,rfl,complete419⟩

def entry419 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block419 (text := code419) rfl size419 checked419

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry408 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry409 ⟨i.val-26,by omega⟩
        · exact entry410 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry411 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry412 ⟨i.val-104,by omega⟩
        · exact entry413 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry414 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry415 ⟨i.val-182,by omega⟩
        · exact entry416 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry417 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry418 ⟨i.val-260,by omega⟩
        · exact entry419 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G034
