module

public import DiskCovering.N26.Lower.B16.K9.Domain.Capped
meta import DiskCovering.N26.Lower.B16.K9.Domain.Capped

@[expose] public section

namespace DiskCovering.N26.Residual.B16NineDomain

def finalTape192 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape192

def finalTape193 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape193

def finalTape194 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape194

def finalTape195 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape195

def finalTape196 : CompactData.Payload := ⟨27, "q 0 @1,p"⟩
attribute [irreducible] finalTape196

private def tapes : List (CoreBlock × CompactData.Payload) := [
  (⟨coreTape192,passCore192⟩,finalTape192),
  (⟨coreTape193,passCore193⟩,finalTape193),
  (⟨coreTape194,passCore194⟩,finalTape194),
  (⟨coreTape195,passCore195⟩,finalTape195),
  (⟨coreTape196,passCore196⟩,finalTape196)
]

private theorem allPassed : finishBatch tapes = true := by native_decide

private theorem finalReceipt {b : CoreBlock} {t : CompactData.Payload} (h : (b,t) ∈ tapes) :
    finishPass b t = true :=
  List.all_eq_true.mp ((finish_batch_spec tapes) ▸ allPassed) (b,t) h

theorem paidFinal192 : finishPass ⟨coreTape192,passCore192⟩ finalTape192=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=0) (by decide +kernel))

theorem paidFinal193 : finishPass ⟨coreTape193,passCore193⟩ finalTape193=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=1) (by decide +kernel))

theorem paidFinal194 : finishPass ⟨coreTape194,passCore194⟩ finalTape194=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=2) (by decide +kernel))

theorem paidFinal195 : finishPass ⟨coreTape195,passCore195⟩ finalTape195=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=3) (by decide +kernel))

theorem paidFinal196 : finishPass ⟨coreTape196,passCore196⟩ finalTape196=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=4) (by decide +kernel))

end DiskCovering.N26.Residual.B16NineDomain
