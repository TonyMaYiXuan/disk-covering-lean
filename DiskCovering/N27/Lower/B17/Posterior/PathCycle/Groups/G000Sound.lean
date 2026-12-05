module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G000Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G000

def block000 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code000,rows000,rfl,complete000⟩

def entry000 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block000 (text := code000) rfl size000 checked000

def block001 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code001,rows001,rfl,complete001⟩

def entry001 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block001 (text := code001) rfl size001 checked001

def block002 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code002,rows002,rfl,complete002⟩

def entry002 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block002 (text := code002) rfl size002 checked002

def block003 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code003,rows003,rfl,complete003⟩

def entry003 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block003 (text := code003) rfl size003 checked003

def block004 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code004,rows004,rfl,complete004⟩

def entry004 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block004 (text := code004) rfl size004 checked004

def block005 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code005,rows005,rfl,complete005⟩

def entry005 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block005 (text := code005) rfl size005 checked005

def block006 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code006,rows006,rfl,complete006⟩

def entry006 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block006 (text := code006) rfl size006 checked006

def block007 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code007,rows007,rfl,complete007⟩

def entry007 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block007 (text := code007) rfl size007 checked007

def block008 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code008,rows008,rfl,complete008⟩

def entry008 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block008 (text := code008) rfl size008 checked008

def block009 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code009,rows009,rfl,complete009⟩

def entry009 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block009 (text := code009) rfl size009 checked009

def block010 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code010,rows010,rfl,complete010⟩

def entry010 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block010 (text := code010) rfl size010 checked010

def block011 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code011,rows011,rfl,complete011⟩

def entry011 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block011 (text := code011) rfl size011 checked011

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry000 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry001 ⟨i.val-26,by omega⟩
        · exact entry002 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry003 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry004 ⟨i.val-104,by omega⟩
        · exact entry005 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry006 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry007 ⟨i.val-182,by omega⟩
        · exact entry008 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry009 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry010 ⟨i.val-260,by omega⟩
        · exact entry011 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G000
