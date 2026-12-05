module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G030Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G030

def block360 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code360,rows360,rfl,complete360⟩

def entry360 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block360 (text := code360) rfl size360 checked360

def block361 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code361,rows361,rfl,complete361⟩

def entry361 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block361 (text := code361) rfl size361 checked361

def block362 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code362,rows362,rfl,complete362⟩

def entry362 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block362 (text := code362) rfl size362 checked362

def block363 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code363,rows363,rfl,complete363⟩

def entry363 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block363 (text := code363) rfl size363 checked363

def block364 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code364,rows364,rfl,complete364⟩

def entry364 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block364 (text := code364) rfl size364 checked364

def block365 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code365,rows365,rfl,complete365⟩

def entry365 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block365 (text := code365) rfl size365 checked365

def block366 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code366,rows366,rfl,complete366⟩

def entry366 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block366 (text := code366) rfl size366 checked366

def block367 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code367,rows367,rfl,complete367⟩

def entry367 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block367 (text := code367) rfl size367 checked367

def block368 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code368,rows368,rfl,complete368⟩

def entry368 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block368 (text := code368) rfl size368 checked368

def block369 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code369,rows369,rfl,complete369⟩

def entry369 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block369 (text := code369) rfl size369 checked369

def block370 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code370,rows370,rfl,complete370⟩

def entry370 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block370 (text := code370) rfl size370 checked370

def block371 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code371,rows371,rfl,complete371⟩

def entry371 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block371 (text := code371) rfl size371 checked371

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry360 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry361 ⟨i.val-26,by omega⟩
        · exact entry362 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry363 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry364 ⟨i.val-104,by omega⟩
        · exact entry365 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry366 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry367 ⟨i.val-182,by omega⟩
        · exact entry368 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry369 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry370 ⟨i.val-260,by omega⟩
        · exact entry371 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G030
