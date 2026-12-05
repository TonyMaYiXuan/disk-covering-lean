module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G012Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G012

def block144 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code144,rows144,rfl,complete144⟩

def entry144 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block144 (text := code144) rfl size144 checked144

def block145 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code145,rows145,rfl,complete145⟩

def entry145 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block145 (text := code145) rfl size145 checked145

def block146 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code146,rows146,rfl,complete146⟩

def entry146 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block146 (text := code146) rfl size146 checked146

def block147 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code147,rows147,rfl,complete147⟩

def entry147 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block147 (text := code147) rfl size147 checked147

def block148 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code148,rows148,rfl,complete148⟩

def entry148 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block148 (text := code148) rfl size148 checked148

def block149 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code149,rows149,rfl,complete149⟩

def entry149 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block149 (text := code149) rfl size149 checked149

def block150 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code150,rows150,rfl,complete150⟩

def entry150 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block150 (text := code150) rfl size150 checked150

def block151 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code151,rows151,rfl,complete151⟩

def entry151 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block151 (text := code151) rfl size151 checked151

def block152 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code152,rows152,rfl,complete152⟩

def entry152 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block152 (text := code152) rfl size152 checked152

def block153 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code153,rows153,rfl,complete153⟩

def entry153 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block153 (text := code153) rfl size153 checked153

def block154 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code154,rows154,rfl,complete154⟩

def entry154 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block154 (text := code154) rfl size154 checked154

def block155 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code155,rows155,rfl,complete155⟩

def entry155 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block155 (text := code155) rfl size155 checked155

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry144 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry145 ⟨i.val-26,by omega⟩
        · exact entry146 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry147 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry148 ⟨i.val-104,by omega⟩
        · exact entry149 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry150 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry151 ⟨i.val-182,by omega⟩
        · exact entry152 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry153 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry154 ⟨i.val-260,by omega⟩
        · exact entry155 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G012
