module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G015Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G015

def block180 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code180,rows180,rfl,complete180⟩

def entry180 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block180 (text := code180) rfl size180 checked180

def block181 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code181,rows181,rfl,complete181⟩

def entry181 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block181 (text := code181) rfl size181 checked181

def block182 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code182,rows182,rfl,complete182⟩

def entry182 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block182 (text := code182) rfl size182 checked182

def block183 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code183,rows183,rfl,complete183⟩

def entry183 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block183 (text := code183) rfl size183 checked183

def block184 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code184,rows184,rfl,complete184⟩

def entry184 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block184 (text := code184) rfl size184 checked184

def block185 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code185,rows185,rfl,complete185⟩

def entry185 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block185 (text := code185) rfl size185 checked185

def block186 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code186,rows186,rfl,complete186⟩

def entry186 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block186 (text := code186) rfl size186 checked186

def block187 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code187,rows187,rfl,complete187⟩

def entry187 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block187 (text := code187) rfl size187 checked187

def block188 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code188,rows188,rfl,complete188⟩

def entry188 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block188 (text := code188) rfl size188 checked188

def block189 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code189,rows189,rfl,complete189⟩

def entry189 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block189 (text := code189) rfl size189 checked189

def block190 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code190,rows190,rfl,complete190⟩

def entry190 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block190 (text := code190) rfl size190 checked190

def block191 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code191,rows191,rfl,complete191⟩

def entry191 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block191 (text := code191) rfl size191 checked191

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry180 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry181 ⟨i.val-26,by omega⟩
        · exact entry182 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry183 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry184 ⟨i.val-104,by omega⟩
        · exact entry185 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry186 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry187 ⟨i.val-182,by omega⟩
        · exact entry188 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry189 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry190 ⟨i.val-260,by omega⟩
        · exact entry191 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G015
