module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G038Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G038

def block456 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code456,rows456,rfl,complete456⟩

def entry456 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block456 (text := code456) rfl size456 checked456

def block457 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code457,rows457,rfl,complete457⟩

def entry457 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block457 (text := code457) rfl size457 checked457

def block458 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code458,rows458,rfl,complete458⟩

def entry458 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block458 (text := code458) rfl size458 checked458

def block459 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code459,rows459,rfl,complete459⟩

def entry459 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block459 (text := code459) rfl size459 checked459

def block460 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code460,rows460,rfl,complete460⟩

def entry460 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block460 (text := code460) rfl size460 checked460

def block461 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code461,rows461,rfl,complete461⟩

def entry461 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block461 (text := code461) rfl size461 checked461

def block462 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code462,rows462,rfl,complete462⟩

def entry462 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block462 (text := code462) rfl size462 checked462

def block463 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code463,rows463,rfl,complete463⟩

def entry463 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block463 (text := code463) rfl size463 checked463

def block464 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code464,rows464,rfl,complete464⟩

def entry464 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block464 (text := code464) rfl size464 checked464

def block465 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code465,rows465,rfl,complete465⟩

def entry465 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block465 (text := code465) rfl size465 checked465

def block466 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code466,rows466,rfl,complete466⟩

def entry466 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block466 (text := code466) rfl size466 checked466

def block467 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code467,rows467,rfl,complete467⟩

def entry467 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block467 (text := code467) rfl size467 checked467

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry456 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry457 ⟨i.val-26,by omega⟩
        · exact entry458 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry459 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry460 ⟨i.val-104,by omega⟩
        · exact entry461 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry462 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry463 ⟨i.val-182,by omega⟩
        · exact entry464 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry465 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry466 ⟨i.val-260,by omega⟩
        · exact entry467 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G038
