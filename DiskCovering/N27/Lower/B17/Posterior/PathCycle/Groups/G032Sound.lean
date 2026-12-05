module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G032Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G032

def block384 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code384,rows384,rfl,complete384⟩

def entry384 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block384 (text := code384) rfl size384 checked384

def block385 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code385,rows385,rfl,complete385⟩

def entry385 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block385 (text := code385) rfl size385 checked385

def block386 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code386,rows386,rfl,complete386⟩

def entry386 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block386 (text := code386) rfl size386 checked386

def block387 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code387,rows387,rfl,complete387⟩

def entry387 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block387 (text := code387) rfl size387 checked387

def block388 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code388,rows388,rfl,complete388⟩

def entry388 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block388 (text := code388) rfl size388 checked388

def block389 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code389,rows389,rfl,complete389⟩

def entry389 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block389 (text := code389) rfl size389 checked389

def block390 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code390,rows390,rfl,complete390⟩

def entry390 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block390 (text := code390) rfl size390 checked390

def block391 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code391,rows391,rfl,complete391⟩

def entry391 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block391 (text := code391) rfl size391 checked391

def block392 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code392,rows392,rfl,complete392⟩

def entry392 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block392 (text := code392) rfl size392 checked392

def block393 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code393,rows393,rfl,complete393⟩

def entry393 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block393 (text := code393) rfl size393 checked393

def block394 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code394,rows394,rfl,complete394⟩

def entry394 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block394 (text := code394) rfl size394 checked394

def block395 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code395,rows395,rfl,complete395⟩

def entry395 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block395 (text := code395) rfl size395 checked395

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry384 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry385 ⟨i.val-26,by omega⟩
        · exact entry386 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry387 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry388 ⟨i.val-104,by omega⟩
        · exact entry389 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry390 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry391 ⟨i.val-182,by omega⟩
        · exact entry392 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry393 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry394 ⟨i.val-260,by omega⟩
        · exact entry395 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G032
