module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G019Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G019

def block228 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code228,rows228,rfl,complete228⟩

def entry228 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block228 (text := code228) rfl size228 checked228

def block229 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code229,rows229,rfl,complete229⟩

def entry229 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block229 (text := code229) rfl size229 checked229

def block230 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code230,rows230,rfl,complete230⟩

def entry230 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block230 (text := code230) rfl size230 checked230

def block231 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code231,rows231,rfl,complete231⟩

def entry231 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block231 (text := code231) rfl size231 checked231

def block232 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code232,rows232,rfl,complete232⟩

def entry232 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block232 (text := code232) rfl size232 checked232

def block233 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code233,rows233,rfl,complete233⟩

def entry233 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block233 (text := code233) rfl size233 checked233

def block234 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code234,rows234,rfl,complete234⟩

def entry234 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block234 (text := code234) rfl size234 checked234

def block235 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code235,rows235,rfl,complete235⟩

def entry235 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block235 (text := code235) rfl size235 checked235

def block236 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code236,rows236,rfl,complete236⟩

def entry236 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block236 (text := code236) rfl size236 checked236

def block237 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code237,rows237,rfl,complete237⟩

def entry237 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block237 (text := code237) rfl size237 checked237

def block238 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code238,rows238,rfl,complete238⟩

def entry238 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block238 (text := code238) rfl size238 checked238

def block239 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code239,rows239,rfl,complete239⟩

def entry239 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block239 (text := code239) rfl size239 checked239

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry228 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry229 ⟨i.val-26,by omega⟩
        · exact entry230 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry231 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry232 ⟨i.val-104,by omega⟩
        · exact entry233 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry234 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry235 ⟨i.val-182,by omega⟩
        · exact entry236 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry237 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry238 ⟨i.val-260,by omega⟩
        · exact entry239 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G019
