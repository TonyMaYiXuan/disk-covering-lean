module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G013Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G013

def block156 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code156,rows156,rfl,complete156⟩

def entry156 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block156 (text := code156) rfl size156 checked156

def block157 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code157,rows157,rfl,complete157⟩

def entry157 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block157 (text := code157) rfl size157 checked157

def block158 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code158,rows158,rfl,complete158⟩

def entry158 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block158 (text := code158) rfl size158 checked158

def block159 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code159,rows159,rfl,complete159⟩

def entry159 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block159 (text := code159) rfl size159 checked159

def block160 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code160,rows160,rfl,complete160⟩

def entry160 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block160 (text := code160) rfl size160 checked160

def block161 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code161,rows161,rfl,complete161⟩

def entry161 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block161 (text := code161) rfl size161 checked161

def block162 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code162,rows162,rfl,complete162⟩

def entry162 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block162 (text := code162) rfl size162 checked162

def block163 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code163,rows163,rfl,complete163⟩

def entry163 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block163 (text := code163) rfl size163 checked163

def block164 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code164,rows164,rfl,complete164⟩

def entry164 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block164 (text := code164) rfl size164 checked164

def block165 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code165,rows165,rfl,complete165⟩

def entry165 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block165 (text := code165) rfl size165 checked165

def block166 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code166,rows166,rfl,complete166⟩

def entry166 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block166 (text := code166) rfl size166 checked166

def block167 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code167,rows167,rfl,complete167⟩

def entry167 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block167 (text := code167) rfl size167 checked167

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry156 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry157 ⟨i.val-26,by omega⟩
        · exact entry158 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry159 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry160 ⟨i.val-104,by omega⟩
        · exact entry161 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry162 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry163 ⟨i.val-182,by omega⟩
        · exact entry164 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry165 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry166 ⟨i.val-260,by omega⟩
        · exact entry167 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G013
