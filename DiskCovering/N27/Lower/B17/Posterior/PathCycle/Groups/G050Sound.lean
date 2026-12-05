module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G050Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G050

def block600 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code600,rows600,rfl,complete600⟩

def entry600 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block600 (text := code600) rfl size600 checked600

def block601 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code601,rows601,rfl,complete601⟩

def entry601 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block601 (text := code601) rfl size601 checked601

def block602 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code602,rows602,rfl,complete602⟩

def entry602 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block602 (text := code602) rfl size602 checked602

def localEntry (i : Fin 75) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h25 : i.val < 25
  · exact entry600 ⟨i.val-0,by omega⟩
  · by_cases h50 : i.val < 50
    · exact entry601 ⟨i.val-25,by omega⟩
    · exact entry602 ⟨i.val-50,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G050
