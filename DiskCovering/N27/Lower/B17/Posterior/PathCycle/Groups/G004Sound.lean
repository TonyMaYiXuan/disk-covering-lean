module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G004Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G004

def block048 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code048,rows048,rfl,complete048⟩

def entry048 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block048 (text := code048) rfl size048 checked048

def block049 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code049,rows049,rfl,complete049⟩

def entry049 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block049 (text := code049) rfl size049 checked049

def block050 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code050,rows050,rfl,complete050⟩

def entry050 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block050 (text := code050) rfl size050 checked050

def block051 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code051,rows051,rfl,complete051⟩

def entry051 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block051 (text := code051) rfl size051 checked051

def block052 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code052,rows052,rfl,complete052⟩

def entry052 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block052 (text := code052) rfl size052 checked052

def block053 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code053,rows053,rfl,complete053⟩

def entry053 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block053 (text := code053) rfl size053 checked053

def block054 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code054,rows054,rfl,complete054⟩

def entry054 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block054 (text := code054) rfl size054 checked054

def block055 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code055,rows055,rfl,complete055⟩

def entry055 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block055 (text := code055) rfl size055 checked055

def block056 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code056,rows056,rfl,complete056⟩

def entry056 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block056 (text := code056) rfl size056 checked056

def block057 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code057,rows057,rfl,complete057⟩

def entry057 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block057 (text := code057) rfl size057 checked057

def block058 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code058,rows058,rfl,complete058⟩

def entry058 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block058 (text := code058) rfl size058 checked058

def block059 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code059,rows059,rfl,complete059⟩

def entry059 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block059 (text := code059) rfl size059 checked059

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry048 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry049 ⟨i.val-26,by omega⟩
        · exact entry050 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry051 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry052 ⟨i.val-104,by omega⟩
        · exact entry053 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry054 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry055 ⟨i.val-182,by omega⟩
        · exact entry056 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry057 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry058 ⟨i.val-260,by omega⟩
        · exact entry059 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G004
