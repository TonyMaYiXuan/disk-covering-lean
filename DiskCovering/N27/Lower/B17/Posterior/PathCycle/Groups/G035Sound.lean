module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G035Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G035

def block420 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code420,rows420,rfl,complete420⟩

def entry420 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block420 (text := code420) rfl size420 checked420

def block421 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code421,rows421,rfl,complete421⟩

def entry421 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block421 (text := code421) rfl size421 checked421

def block422 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code422,rows422,rfl,complete422⟩

def entry422 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block422 (text := code422) rfl size422 checked422

def block423 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code423,rows423,rfl,complete423⟩

def entry423 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block423 (text := code423) rfl size423 checked423

def block424 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code424,rows424,rfl,complete424⟩

def entry424 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block424 (text := code424) rfl size424 checked424

def block425 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code425,rows425,rfl,complete425⟩

def entry425 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block425 (text := code425) rfl size425 checked425

def block426 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code426,rows426,rfl,complete426⟩

def entry426 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block426 (text := code426) rfl size426 checked426

def block427 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code427,rows427,rfl,complete427⟩

def entry427 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block427 (text := code427) rfl size427 checked427

def block428 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code428,rows428,rfl,complete428⟩

def entry428 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block428 (text := code428) rfl size428 checked428

def block429 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code429,rows429,rfl,complete429⟩

def entry429 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block429 (text := code429) rfl size429 checked429

def block430 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code430,rows430,rfl,complete430⟩

def entry430 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block430 (text := code430) rfl size430 checked430

def block431 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code431,rows431,rfl,complete431⟩

def entry431 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block431 (text := code431) rfl size431 checked431

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry420 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry421 ⟨i.val-26,by omega⟩
        · exact entry422 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry423 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry424 ⟨i.val-104,by omega⟩
        · exact entry425 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry426 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry427 ⟨i.val-182,by omega⟩
        · exact entry428 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry429 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry430 ⟨i.val-260,by omega⟩
        · exact entry431 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G035
