module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G001Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G001

def block012 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code012,rows012,rfl,complete012⟩

def entry012 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block012 (text := code012) rfl size012 checked012

def block013 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code013,rows013,rfl,complete013⟩

def entry013 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block013 (text := code013) rfl size013 checked013

def block014 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code014,rows014,rfl,complete014⟩

def entry014 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block014 (text := code014) rfl size014 checked014

def block015 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code015,rows015,rfl,complete015⟩

def entry015 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block015 (text := code015) rfl size015 checked015

def block016 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code016,rows016,rfl,complete016⟩

def entry016 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block016 (text := code016) rfl size016 checked016

def block017 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code017,rows017,rfl,complete017⟩

def entry017 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block017 (text := code017) rfl size017 checked017

def block018 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code018,rows018,rfl,complete018⟩

def entry018 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block018 (text := code018) rfl size018 checked018

def block019 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code019,rows019,rfl,complete019⟩

def entry019 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block019 (text := code019) rfl size019 checked019

def block020 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code020,rows020,rfl,complete020⟩

def entry020 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block020 (text := code020) rfl size020 checked020

def block021 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code021,rows021,rfl,complete021⟩

def entry021 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block021 (text := code021) rfl size021 checked021

def block022 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code022,rows022,rfl,complete022⟩

def entry022 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block022 (text := code022) rfl size022 checked022

def block023 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code023,rows023,rfl,complete023⟩

def entry023 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block023 (text := code023) rfl size023 checked023

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry012 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry013 ⟨i.val-26,by omega⟩
        · exact entry014 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry015 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry016 ⟨i.val-104,by omega⟩
        · exact entry017 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry018 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry019 ⟨i.val-182,by omega⟩
        · exact entry020 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry021 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry022 ⟨i.val-260,by omega⟩
        · exact entry023 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G001
