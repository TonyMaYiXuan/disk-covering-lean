module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G002Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G002

def block024 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code024,rows024,rfl,complete024⟩

def entry024 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block024 (text := code024) rfl size024 checked024

def block025 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code025,rows025,rfl,complete025⟩

def entry025 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block025 (text := code025) rfl size025 checked025

def block026 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code026,rows026,rfl,complete026⟩

def entry026 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block026 (text := code026) rfl size026 checked026

def block027 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code027,rows027,rfl,complete027⟩

def entry027 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block027 (text := code027) rfl size027 checked027

def block028 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code028,rows028,rfl,complete028⟩

def entry028 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block028 (text := code028) rfl size028 checked028

def block029 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code029,rows029,rfl,complete029⟩

def entry029 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block029 (text := code029) rfl size029 checked029

def block030 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code030,rows030,rfl,complete030⟩

def entry030 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block030 (text := code030) rfl size030 checked030

def block031 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code031,rows031,rfl,complete031⟩

def entry031 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block031 (text := code031) rfl size031 checked031

def block032 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code032,rows032,rfl,complete032⟩

def entry032 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block032 (text := code032) rfl size032 checked032

def block033 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code033,rows033,rfl,complete033⟩

def entry033 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block033 (text := code033) rfl size033 checked033

def block034 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code034,rows034,rfl,complete034⟩

def entry034 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block034 (text := code034) rfl size034 checked034

def block035 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code035,rows035,rfl,complete035⟩

def entry035 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block035 (text := code035) rfl size035 checked035

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry024 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry025 ⟨i.val-26,by omega⟩
        · exact entry026 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry027 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry028 ⟨i.val-104,by omega⟩
        · exact entry029 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry030 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry031 ⟨i.val-182,by omega⟩
        · exact entry032 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry033 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry034 ⟨i.val-260,by omega⟩
        · exact entry035 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G002
