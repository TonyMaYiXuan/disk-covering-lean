module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G041Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G041

def block492 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code492,rows492,rfl,complete492⟩

def entry492 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block492 (text := code492) rfl size492 checked492

def block493 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code493,rows493,rfl,complete493⟩

def entry493 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block493 (text := code493) rfl size493 checked493

def block494 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code494,rows494,rfl,complete494⟩

def entry494 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block494 (text := code494) rfl size494 checked494

def block495 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code495,rows495,rfl,complete495⟩

def entry495 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block495 (text := code495) rfl size495 checked495

def block496 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code496,rows496,rfl,complete496⟩

def entry496 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block496 (text := code496) rfl size496 checked496

def block497 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code497,rows497,rfl,complete497⟩

def entry497 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block497 (text := code497) rfl size497 checked497

def block498 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code498,rows498,rfl,complete498⟩

def entry498 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block498 (text := code498) rfl size498 checked498

def block499 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code499,rows499,rfl,complete499⟩

def entry499 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block499 (text := code499) rfl size499 checked499

def block500 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code500,rows500,rfl,complete500⟩

def entry500 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block500 (text := code500) rfl size500 checked500

def block501 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code501,rows501,rfl,complete501⟩

def entry501 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block501 (text := code501) rfl size501 checked501

def block502 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code502,rows502,rfl,complete502⟩

def entry502 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block502 (text := code502) rfl size502 checked502

def block503 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code503,rows503,rfl,complete503⟩

def entry503 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block503 (text := code503) rfl size503 checked503

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry492 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry493 ⟨i.val-26,by omega⟩
        · exact entry494 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry495 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry496 ⟨i.val-104,by omega⟩
        · exact entry497 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry498 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry499 ⟨i.val-182,by omega⟩
        · exact entry500 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry501 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry502 ⟨i.val-260,by omega⟩
        · exact entry503 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G041
