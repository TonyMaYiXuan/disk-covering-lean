module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G016Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G016

def block192 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code192,rows192,rfl,complete192⟩

def entry192 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block192 (text := code192) rfl size192 checked192

def block193 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code193,rows193,rfl,complete193⟩

def entry193 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block193 (text := code193) rfl size193 checked193

def block194 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code194,rows194,rfl,complete194⟩

def entry194 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block194 (text := code194) rfl size194 checked194

def block195 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code195,rows195,rfl,complete195⟩

def entry195 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block195 (text := code195) rfl size195 checked195

def block196 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code196,rows196,rfl,complete196⟩

def entry196 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block196 (text := code196) rfl size196 checked196

def block197 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code197,rows197,rfl,complete197⟩

def entry197 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block197 (text := code197) rfl size197 checked197

def block198 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code198,rows198,rfl,complete198⟩

def entry198 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block198 (text := code198) rfl size198 checked198

def block199 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code199,rows199,rfl,complete199⟩

def entry199 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block199 (text := code199) rfl size199 checked199

def block200 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code200,rows200,rfl,complete200⟩

def entry200 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block200 (text := code200) rfl size200 checked200

def block201 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code201,rows201,rfl,complete201⟩

def entry201 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block201 (text := code201) rfl size201 checked201

def block202 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code202,rows202,rfl,complete202⟩

def entry202 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block202 (text := code202) rfl size202 checked202

def block203 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code203,rows203,rfl,complete203⟩

def entry203 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block203 (text := code203) rfl size203 checked203

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry192 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry193 ⟨i.val-26,by omega⟩
        · exact entry194 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry195 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry196 ⟨i.val-104,by omega⟩
        · exact entry197 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry198 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry199 ⟨i.val-182,by omega⟩
        · exact entry200 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry201 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry202 ⟨i.val-260,by omega⟩
        · exact entry203 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G016
