module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G025Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G025

def block300 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code300,rows300,rfl,complete300⟩

def entry300 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block300 (text := code300) rfl size300 checked300

def block301 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code301,rows301,rfl,complete301⟩

def entry301 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block301 (text := code301) rfl size301 checked301

def block302 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code302,rows302,rfl,complete302⟩

def entry302 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block302 (text := code302) rfl size302 checked302

def block303 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code303,rows303,rfl,complete303⟩

def entry303 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block303 (text := code303) rfl size303 checked303

def block304 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code304,rows304,rfl,complete304⟩

def entry304 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block304 (text := code304) rfl size304 checked304

def block305 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code305,rows305,rfl,complete305⟩

def entry305 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block305 (text := code305) rfl size305 checked305

def block306 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code306,rows306,rfl,complete306⟩

def entry306 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block306 (text := code306) rfl size306 checked306

def block307 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code307,rows307,rfl,complete307⟩

def entry307 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block307 (text := code307) rfl size307 checked307

def block308 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code308,rows308,rfl,complete308⟩

def entry308 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block308 (text := code308) rfl size308 checked308

def block309 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code309,rows309,rfl,complete309⟩

def entry309 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block309 (text := code309) rfl size309 checked309

def block310 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code310,rows310,rfl,complete310⟩

def entry310 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block310 (text := code310) rfl size310 checked310

def block311 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code311,rows311,rfl,complete311⟩

def entry311 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block311 (text := code311) rfl size311 checked311

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry300 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry301 ⟨i.val-26,by omega⟩
        · exact entry302 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry303 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry304 ⟨i.val-104,by omega⟩
        · exact entry305 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry306 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry307 ⟨i.val-182,by omega⟩
        · exact entry308 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry309 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry310 ⟨i.val-260,by omega⟩
        · exact entry311 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G025
