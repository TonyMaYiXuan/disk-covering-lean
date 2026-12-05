module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G003Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G003

def block036 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code036,rows036,rfl,complete036⟩

def entry036 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block036 (text := code036) rfl size036 checked036

def block037 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code037,rows037,rfl,complete037⟩

def entry037 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block037 (text := code037) rfl size037 checked037

def block038 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code038,rows038,rfl,complete038⟩

def entry038 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block038 (text := code038) rfl size038 checked038

def block039 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code039,rows039,rfl,complete039⟩

def entry039 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block039 (text := code039) rfl size039 checked039

def block040 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code040,rows040,rfl,complete040⟩

def entry040 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block040 (text := code040) rfl size040 checked040

def block041 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code041,rows041,rfl,complete041⟩

def entry041 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block041 (text := code041) rfl size041 checked041

def block042 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code042,rows042,rfl,complete042⟩

def entry042 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block042 (text := code042) rfl size042 checked042

def block043 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code043,rows043,rfl,complete043⟩

def entry043 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block043 (text := code043) rfl size043 checked043

def block044 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code044,rows044,rfl,complete044⟩

def entry044 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block044 (text := code044) rfl size044 checked044

def block045 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code045,rows045,rfl,complete045⟩

def entry045 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block045 (text := code045) rfl size045 checked045

def block046 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code046,rows046,rfl,complete046⟩

def entry046 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block046 (text := code046) rfl size046 checked046

def block047 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code047,rows047,rfl,complete047⟩

def entry047 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block047 (text := code047) rfl size047 checked047

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry036 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry037 ⟨i.val-26,by omega⟩
        · exact entry038 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry039 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry040 ⟨i.val-104,by omega⟩
        · exact entry041 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry042 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry043 ⟨i.val-182,by omega⟩
        · exact entry044 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry045 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry046 ⟨i.val-260,by omega⟩
        · exact entry047 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G003
