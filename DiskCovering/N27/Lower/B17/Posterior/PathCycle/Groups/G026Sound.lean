module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G026Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G026

def block312 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code312,rows312,rfl,complete312⟩

def entry312 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block312 (text := code312) rfl size312 checked312

def block313 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code313,rows313,rfl,complete313⟩

def entry313 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block313 (text := code313) rfl size313 checked313

def block314 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code314,rows314,rfl,complete314⟩

def entry314 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block314 (text := code314) rfl size314 checked314

def block315 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code315,rows315,rfl,complete315⟩

def entry315 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block315 (text := code315) rfl size315 checked315

def block316 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code316,rows316,rfl,complete316⟩

def entry316 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block316 (text := code316) rfl size316 checked316

def block317 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code317,rows317,rfl,complete317⟩

def entry317 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block317 (text := code317) rfl size317 checked317

def block318 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code318,rows318,rfl,complete318⟩

def entry318 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block318 (text := code318) rfl size318 checked318

def block319 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code319,rows319,rfl,complete319⟩

def entry319 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block319 (text := code319) rfl size319 checked319

def block320 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code320,rows320,rfl,complete320⟩

def entry320 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block320 (text := code320) rfl size320 checked320

def block321 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code321,rows321,rfl,complete321⟩

def entry321 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block321 (text := code321) rfl size321 checked321

def block322 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code322,rows322,rfl,complete322⟩

def entry322 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block322 (text := code322) rfl size322 checked322

def block323 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code323,rows323,rfl,complete323⟩

def entry323 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block323 (text := code323) rfl size323 checked323

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry312 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry313 ⟨i.val-26,by omega⟩
        · exact entry314 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry315 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry316 ⟨i.val-104,by omega⟩
        · exact entry317 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry318 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry319 ⟨i.val-182,by omega⟩
        · exact entry320 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry321 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry322 ⟨i.val-260,by omega⟩
        · exact entry323 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G026
