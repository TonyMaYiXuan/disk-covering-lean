module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G010Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G010

def block120 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code120,rows120,rfl,complete120⟩

def entry120 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block120 (text := code120) rfl size120 checked120

def block121 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code121,rows121,rfl,complete121⟩

def entry121 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block121 (text := code121) rfl size121 checked121

def block122 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code122,rows122,rfl,complete122⟩

def entry122 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block122 (text := code122) rfl size122 checked122

def block123 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code123,rows123,rfl,complete123⟩

def entry123 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block123 (text := code123) rfl size123 checked123

def block124 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code124,rows124,rfl,complete124⟩

def entry124 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block124 (text := code124) rfl size124 checked124

def block125 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code125,rows125,rfl,complete125⟩

def entry125 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block125 (text := code125) rfl size125 checked125

def block126 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code126,rows126,rfl,complete126⟩

def entry126 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block126 (text := code126) rfl size126 checked126

def block127 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code127,rows127,rfl,complete127⟩

def entry127 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block127 (text := code127) rfl size127 checked127

def block128 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code128,rows128,rfl,complete128⟩

def entry128 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block128 (text := code128) rfl size128 checked128

def block129 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code129,rows129,rfl,complete129⟩

def entry129 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block129 (text := code129) rfl size129 checked129

def block130 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code130,rows130,rfl,complete130⟩

def entry130 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block130 (text := code130) rfl size130 checked130

def block131 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code131,rows131,rfl,complete131⟩

def entry131 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block131 (text := code131) rfl size131 checked131

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry120 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry121 ⟨i.val-26,by omega⟩
        · exact entry122 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry123 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry124 ⟨i.val-104,by omega⟩
        · exact entry125 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry126 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry127 ⟨i.val-182,by omega⟩
        · exact entry128 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry129 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry130 ⟨i.val-260,by omega⟩
        · exact entry131 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G010
