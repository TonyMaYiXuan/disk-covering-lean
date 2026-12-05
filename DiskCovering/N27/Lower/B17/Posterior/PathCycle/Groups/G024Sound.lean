module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G024Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G024

def block288 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code288,rows288,rfl,complete288⟩

def entry288 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block288 (text := code288) rfl size288 checked288

def block289 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code289,rows289,rfl,complete289⟩

def entry289 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block289 (text := code289) rfl size289 checked289

def block290 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code290,rows290,rfl,complete290⟩

def entry290 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block290 (text := code290) rfl size290 checked290

def block291 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code291,rows291,rfl,complete291⟩

def entry291 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block291 (text := code291) rfl size291 checked291

def block292 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code292,rows292,rfl,complete292⟩

def entry292 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block292 (text := code292) rfl size292 checked292

def block293 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code293,rows293,rfl,complete293⟩

def entry293 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block293 (text := code293) rfl size293 checked293

def block294 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code294,rows294,rfl,complete294⟩

def entry294 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block294 (text := code294) rfl size294 checked294

def block295 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code295,rows295,rfl,complete295⟩

def entry295 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block295 (text := code295) rfl size295 checked295

def block296 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code296,rows296,rfl,complete296⟩

def entry296 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block296 (text := code296) rfl size296 checked296

def block297 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code297,rows297,rfl,complete297⟩

def entry297 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block297 (text := code297) rfl size297 checked297

def block298 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code298,rows298,rfl,complete298⟩

def entry298 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block298 (text := code298) rfl size298 checked298

def block299 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code299,rows299,rfl,complete299⟩

def entry299 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block299 (text := code299) rfl size299 checked299

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry288 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry289 ⟨i.val-26,by omega⟩
        · exact entry290 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry291 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry292 ⟨i.val-104,by omega⟩
        · exact entry293 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry294 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry295 ⟨i.val-182,by omega⟩
        · exact entry296 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry297 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry298 ⟨i.val-260,by omega⟩
        · exact entry299 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G024
