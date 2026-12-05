module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G018Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G018

def block216 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code216,rows216,rfl,complete216⟩

def entry216 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block216 (text := code216) rfl size216 checked216

def block217 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code217,rows217,rfl,complete217⟩

def entry217 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block217 (text := code217) rfl size217 checked217

def block218 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code218,rows218,rfl,complete218⟩

def entry218 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block218 (text := code218) rfl size218 checked218

def block219 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code219,rows219,rfl,complete219⟩

def entry219 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block219 (text := code219) rfl size219 checked219

def block220 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code220,rows220,rfl,complete220⟩

def entry220 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block220 (text := code220) rfl size220 checked220

def block221 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code221,rows221,rfl,complete221⟩

def entry221 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block221 (text := code221) rfl size221 checked221

def block222 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code222,rows222,rfl,complete222⟩

def entry222 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block222 (text := code222) rfl size222 checked222

def block223 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code223,rows223,rfl,complete223⟩

def entry223 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block223 (text := code223) rfl size223 checked223

def block224 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code224,rows224,rfl,complete224⟩

def entry224 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block224 (text := code224) rfl size224 checked224

def block225 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code225,rows225,rfl,complete225⟩

def entry225 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block225 (text := code225) rfl size225 checked225

def block226 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code226,rows226,rfl,complete226⟩

def entry226 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block226 (text := code226) rfl size226 checked226

def block227 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code227,rows227,rfl,complete227⟩

def entry227 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block227 (text := code227) rfl size227 checked227

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry216 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry217 ⟨i.val-26,by omega⟩
        · exact entry218 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry219 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry220 ⟨i.val-104,by omega⟩
        · exact entry221 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry222 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry223 ⟨i.val-182,by omega⟩
        · exact entry224 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry225 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry226 ⟨i.val-260,by omega⟩
        · exact entry227 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G018
