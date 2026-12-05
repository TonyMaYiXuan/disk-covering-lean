module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G009Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G009

def block108 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code108,rows108,rfl,complete108⟩

def entry108 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block108 (text := code108) rfl size108 checked108

def block109 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code109,rows109,rfl,complete109⟩

def entry109 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block109 (text := code109) rfl size109 checked109

def block110 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code110,rows110,rfl,complete110⟩

def entry110 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block110 (text := code110) rfl size110 checked110

def block111 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code111,rows111,rfl,complete111⟩

def entry111 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block111 (text := code111) rfl size111 checked111

def block112 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code112,rows112,rfl,complete112⟩

def entry112 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block112 (text := code112) rfl size112 checked112

def block113 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code113,rows113,rfl,complete113⟩

def entry113 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block113 (text := code113) rfl size113 checked113

def block114 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code114,rows114,rfl,complete114⟩

def entry114 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block114 (text := code114) rfl size114 checked114

def block115 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code115,rows115,rfl,complete115⟩

def entry115 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block115 (text := code115) rfl size115 checked115

def block116 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code116,rows116,rfl,complete116⟩

def entry116 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block116 (text := code116) rfl size116 checked116

def block117 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code117,rows117,rfl,complete117⟩

def entry117 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block117 (text := code117) rfl size117 checked117

def block118 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code118,rows118,rfl,complete118⟩

def entry118 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block118 (text := code118) rfl size118 checked118

def block119 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code119,rows119,rfl,complete119⟩

def entry119 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block119 (text := code119) rfl size119 checked119

def localEntry (i : Fin 312) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h156 : i.val < 156
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry108 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry109 ⟨i.val-26,by omega⟩
        · exact entry110 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry111 ⟨i.val-78,by omega⟩
      · by_cases h130 : i.val < 130
        · exact entry112 ⟨i.val-104,by omega⟩
        · exact entry113 ⟨i.val-130,by omega⟩
  · by_cases h234 : i.val < 234
    · by_cases h182 : i.val < 182
      · exact entry114 ⟨i.val-156,by omega⟩
      · by_cases h208 : i.val < 208
        · exact entry115 ⟨i.val-182,by omega⟩
        · exact entry116 ⟨i.val-208,by omega⟩
    · by_cases h260 : i.val < 260
      · exact entry117 ⟨i.val-234,by omega⟩
      · by_cases h286 : i.val < 286
        · exact entry118 ⟨i.val-260,by omega⟩
        · exact entry119 ⟨i.val-286,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G009
