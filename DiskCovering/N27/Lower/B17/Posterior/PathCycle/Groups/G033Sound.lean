module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G033Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G033

def block396 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code396,rows396,rfl,complete396⟩

def entry396 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block396 (text := code396) rfl size396 checked396

def block397 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code397,rows397,rfl,complete397⟩

def entry397 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block397 (text := code397) rfl size397 checked397

def block398 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code398,rows398,rfl,complete398⟩

def entry398 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block398 (text := code398) rfl size398 checked398

def block399 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code399,rows399,rfl,complete399⟩

def entry399 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block399 (text := code399) rfl size399 checked399

def block400 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code400,rows400,rfl,complete400⟩

def entry400 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block400 (text := code400) rfl size400 checked400

def block401 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code401,rows401,rfl,complete401⟩

def entry401 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block401 (text := code401) rfl size401 checked401

def block402 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code402,rows402,rfl,complete402⟩

def entry402 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block402 (text := code402) rfl size402 checked402

def block403 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code403,rows403,rfl,complete403⟩

def entry403 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block403 (text := code403) rfl size403 checked403

def block404 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code404,rows404,rfl,complete404⟩

def entry404 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block404 (text := code404) rfl size404 checked404

def block405 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code405,rows405,rfl,complete405⟩

def entry405 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block405 (text := code405) rfl size405 checked405

def block406 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code406,rows406,rfl,complete406⟩

def entry406 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block406 (text := code406) rfl size406 checked406

def block407 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code407,rows407,rfl,complete407⟩

def entry407 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block407 (text := code407) rfl size407 checked407

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry396 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry397 ⟨i.val-26,by omega⟩
        · exact entry398 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry399 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry400 ⟨i.val-104,by omega⟩
        · exact entry401 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry402 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry403 ⟨i.val-182,by omega⟩
        · exact entry404 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry405 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry406 ⟨i.val-260,by omega⟩
        · exact entry407 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G033
