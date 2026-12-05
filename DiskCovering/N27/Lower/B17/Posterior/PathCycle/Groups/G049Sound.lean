module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G049Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G049

def block588 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code588,rows588,rfl,complete588⟩

def entry588 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block588 (text := code588) rfl size588 checked588

def block589 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code589,rows589,rfl,complete589⟩

def entry589 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block589 (text := code589) rfl size589 checked589

def block590 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code590,rows590,rfl,complete590⟩

def entry590 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block590 (text := code590) rfl size590 checked590

def block591 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code591,rows591,rfl,complete591⟩

def entry591 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block591 (text := code591) rfl size591 checked591

def block592 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code592,rows592,rfl,complete592⟩

def entry592 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block592 (text := code592) rfl size592 checked592

def block593 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code593,rows593,rfl,complete593⟩

def entry593 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block593 (text := code593) rfl size593 checked593

def block594 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code594,rows594,rfl,complete594⟩

def entry594 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block594 (text := code594) rfl size594 checked594

def block595 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code595,rows595,rfl,complete595⟩

def entry595 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block595 (text := code595) rfl size595 checked595

def block596 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code596,rows596,rfl,complete596⟩

def entry596 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block596 (text := code596) rfl size596 checked596

def block597 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code597,rows597,rfl,complete597⟩

def entry597 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block597 (text := code597) rfl size597 checked597

def block598 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code598,rows598,rfl,complete598⟩

def entry598 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block598 (text := code598) rfl size598 checked598

def block599 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code599,rows599,rfl,complete599⟩

def entry599 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block599 (text := code599) rfl size599 checked599

def localEntry (i : Fin 300) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h150 : i.val < 150
  · by_cases h75 : i.val < 75
    · by_cases h25 : i.val < 25
      · exact entry588 ⟨i.val-0,by omega⟩
      · by_cases h50 : i.val < 50
        · exact entry589 ⟨i.val-25,by omega⟩
        · exact entry590 ⟨i.val-50,by omega⟩
    · by_cases h100 : i.val < 100
      · exact entry591 ⟨i.val-75,by omega⟩
      · by_cases h125 : i.val < 125
        · exact entry592 ⟨i.val-100,by omega⟩
        · exact entry593 ⟨i.val-125,by omega⟩
  · by_cases h225 : i.val < 225
    · by_cases h175 : i.val < 175
      · exact entry594 ⟨i.val-150,by omega⟩
      · by_cases h200 : i.val < 200
        · exact entry595 ⟨i.val-175,by omega⟩
        · exact entry596 ⟨i.val-200,by omega⟩
    · by_cases h250 : i.val < 250
      · exact entry597 ⟨i.val-225,by omega⟩
      · by_cases h275 : i.val < 275
        · exact entry598 ⟨i.val-250,by omega⟩
        · exact entry599 ⟨i.val-275,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G049
