module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G048Check
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Binding

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G048

def block576 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code576,rows576,rfl,complete576⟩

def entry576 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block576 (text := code576) rfl size576 checked576

def block577 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code577,rows577,rfl,complete577⟩

def entry577 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block577 (text := code577) rfl size577 checked577

def block578 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code578,rows578,rfl,complete578⟩

def entry578 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block578 (text := code578) rfl size578 checked578

def block579 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code579,rows579,rfl,complete579⟩

def entry579 : Fin 26 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block579 (text := code579) rfl size579 checked579

def block580 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code580,rows580,rfl,complete580⟩

def entry580 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block580 (text := code580) rfl size580 checked580

def block581 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code581,rows581,rfl,complete581⟩

def entry581 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block581 (text := code581) rfl size581 checked581

def block582 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code582,rows582,rfl,complete582⟩

def entry582 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block582 (text := code582) rfl size582 checked582

def block583 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code583,rows583,rfl,complete583⟩

def entry583 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block583 (text := code583) rfl size583 checked583

def block584 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code584,rows584,rfl,complete584⟩

def entry584 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block584 (text := code584) rfl size584 checked584

def block585 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code585,rows585,rfl,complete585⟩

def entry585 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block585 (text := code585) rfl size585 checked585

def block586 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code586,rows586,rfl,complete586⟩

def entry586 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block586 (text := code586) rfl size586 checked586

def block587 : IndexedBlocks.DecodedBlock (decodeRows Physical.pool) :=
  ⟨code587,rows587,rfl,complete587⟩

def entry587 : Fin 25 → PhaseClosure.FiniteExitBank.Entry 16 :=
  entry block587 (text := code587) rfl size587 checked587

def localEntry (i : Fin 304) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h154 : i.val < 154
  · by_cases h78 : i.val < 78
    · by_cases h26 : i.val < 26
      · exact entry576 ⟨i.val-0,by omega⟩
      · by_cases h52 : i.val < 52
        · exact entry577 ⟨i.val-26,by omega⟩
        · exact entry578 ⟨i.val-52,by omega⟩
    · by_cases h104 : i.val < 104
      · exact entry579 ⟨i.val-78,by omega⟩
      · by_cases h129 : i.val < 129
        · exact entry580 ⟨i.val-104,by omega⟩
        · exact entry581 ⟨i.val-129,by omega⟩
  · by_cases h229 : i.val < 229
    · by_cases h179 : i.val < 179
      · exact entry582 ⟨i.val-154,by omega⟩
      · by_cases h204 : i.val < 204
        · exact entry583 ⟨i.val-179,by omega⟩
        · exact entry584 ⟨i.val-204,by omega⟩
    · by_cases h254 : i.val < 254
      · exact entry585 ⟨i.val-229,by omega⟩
      · by_cases h279 : i.val < 279
        · exact entry586 ⟨i.val-254,by omega⟩
        · exact entry587 ⟨i.val-279,by omega⟩

end DiskCovering.N27.Posterior.PathCycle.G048
