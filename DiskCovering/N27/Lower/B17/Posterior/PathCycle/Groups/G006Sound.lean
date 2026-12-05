module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G006Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G006

def block072 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code072,rows072,rfl,complete072⟩

def entry072 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block072 (text := code072) rfl size072 checked072

def block073 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code073,rows073,rfl,complete073⟩

def entry073 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block073 (text := code073) rfl size073 checked073

def block074 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code074,rows074,rfl,complete074⟩

def entry074 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block074 (text := code074) rfl size074 checked074

def block075 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code075,rows075,rfl,complete075⟩

def entry075 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block075 (text := code075) rfl size075 checked075

def block076 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code076,rows076,rfl,complete076⟩

def entry076 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block076 (text := code076) rfl size076 checked076

def block077 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code077,rows077,rfl,complete077⟩

def entry077 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block077 (text := code077) rfl size077 checked077

def block078 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code078,rows078,rfl,complete078⟩

def entry078 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block078 (text := code078) rfl size078 checked078

def block079 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code079,rows079,rfl,complete079⟩

def entry079 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block079 (text := code079) rfl size079 checked079

def block080 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code080,rows080,rfl,complete080⟩

def entry080 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block080 (text := code080) rfl size080 checked080

def block081 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code081,rows081,rfl,complete081⟩

def entry081 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block081 (text := code081) rfl size081 checked081

def block082 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code082,rows082,rfl,complete082⟩

def entry082 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block082 (text := code082) rfl size082 checked082

def block083 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code083,rows083,rfl,complete083⟩

def entry083 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block083 (text := code083) rfl size083 checked083

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry072 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry073 ⟨i.val-26,by omega⟩
        · exact entry074 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry075 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry076 ⟨i.val-104,by omega⟩
        · exact entry077 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry078 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry079 ⟨i.val-182,by omega⟩
        · exact entry080 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry081 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry082 ⟨i.val-260,by omega⟩
        · exact entry083 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G006
