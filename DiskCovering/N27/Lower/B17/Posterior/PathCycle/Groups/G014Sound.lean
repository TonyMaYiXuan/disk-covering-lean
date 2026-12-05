module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G014Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G014

def block168 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code168,rows168,rfl,complete168⟩

def entry168 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block168 (text := code168) rfl size168 checked168

def block169 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code169,rows169,rfl,complete169⟩

def entry169 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block169 (text := code169) rfl size169 checked169

def block170 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code170,rows170,rfl,complete170⟩

def entry170 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block170 (text := code170) rfl size170 checked170

def block171 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code171,rows171,rfl,complete171⟩

def entry171 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block171 (text := code171) rfl size171 checked171

def block172 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code172,rows172,rfl,complete172⟩

def entry172 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block172 (text := code172) rfl size172 checked172

def block173 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code173,rows173,rfl,complete173⟩

def entry173 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block173 (text := code173) rfl size173 checked173

def block174 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code174,rows174,rfl,complete174⟩

def entry174 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block174 (text := code174) rfl size174 checked174

def block175 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code175,rows175,rfl,complete175⟩

def entry175 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block175 (text := code175) rfl size175 checked175

def block176 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code176,rows176,rfl,complete176⟩

def entry176 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block176 (text := code176) rfl size176 checked176

def block177 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code177,rows177,rfl,complete177⟩

def entry177 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block177 (text := code177) rfl size177 checked177

def block178 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code178,rows178,rfl,complete178⟩

def entry178 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block178 (text := code178) rfl size178 checked178

def block179 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code179,rows179,rfl,complete179⟩

def entry179 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block179 (text := code179) rfl size179 checked179

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry168 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry169 ⟨i.val-26,by omega⟩
        · exact entry170 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry171 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry172 ⟨i.val-104,by omega⟩
        · exact entry173 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry174 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry175 ⟨i.val-182,by omega⟩
        · exact entry176 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry177 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry178 ⟨i.val-260,by omega⟩
        · exact entry179 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G014
