module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G007Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G007

def block084 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code084,rows084,rfl,complete084⟩

def entry084 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block084 (text := code084) rfl size084 checked084

def block085 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code085,rows085,rfl,complete085⟩

def entry085 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block085 (text := code085) rfl size085 checked085

def block086 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code086,rows086,rfl,complete086⟩

def entry086 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block086 (text := code086) rfl size086 checked086

def block087 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code087,rows087,rfl,complete087⟩

def entry087 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block087 (text := code087) rfl size087 checked087

def block088 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code088,rows088,rfl,complete088⟩

def entry088 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block088 (text := code088) rfl size088 checked088

def block089 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code089,rows089,rfl,complete089⟩

def entry089 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block089 (text := code089) rfl size089 checked089

def block090 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code090,rows090,rfl,complete090⟩

def entry090 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block090 (text := code090) rfl size090 checked090

def block091 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code091,rows091,rfl,complete091⟩

def entry091 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block091 (text := code091) rfl size091 checked091

def block092 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code092,rows092,rfl,complete092⟩

def entry092 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block092 (text := code092) rfl size092 checked092

def block093 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code093,rows093,rfl,complete093⟩

def entry093 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block093 (text := code093) rfl size093 checked093

def block094 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code094,rows094,rfl,complete094⟩

def entry094 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block094 (text := code094) rfl size094 checked094

def block095 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code095,rows095,rfl,complete095⟩

def entry095 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block095 (text := code095) rfl size095 checked095

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry084 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry085 ⟨i.val-26,by omega⟩
        · exact entry086 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry087 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry088 ⟨i.val-104,by omega⟩
        · exact entry089 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry090 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry091 ⟨i.val-182,by omega⟩
        · exact entry092 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry093 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry094 ⟨i.val-260,by omega⟩
        · exact entry095 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G007
