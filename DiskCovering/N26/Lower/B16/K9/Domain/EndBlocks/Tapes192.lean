module

public import DiskCovering.N26.Lower.B16.K9.Domain.Capped
meta import DiskCovering.N26.Lower.B16.K9.Domain.Capped

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Domain.EndBlocks.Residual.B16NineDomain
open DiskCovering.N26.Lower.B16.K9.Domain.Residual.B16NineDomain (CoreBlock finishBatch finishPass finish_batch_spec)
open CoreBlocks.Residual.B16NineDomain (coreTape192 coreTape193 coreTape194 coreTape195 coreTape196 passCore192 passCore193 passCore194 passCore195 passCore196)

def finalTape192 : Exact.Certificate.CompactStream.Payload := ⟨49, r"00C1&1@l5z1@lNO001He5C8xG0@np500"⟩
attribute [irreducible] finalTape192

def finalTape193 : Exact.Certificate.CompactStream.Payload := ⟨49, r"00C1&1@l5z1@lNO001He5C8xG0@np500"⟩
attribute [irreducible] finalTape193

def finalTape194 : Exact.Certificate.CompactStream.Payload := ⟨49, r"00C1&1@l5z1@lNO001He5C8xG0@np500"⟩
attribute [irreducible] finalTape194

def finalTape195 : Exact.Certificate.CompactStream.Payload := ⟨49, r"00C1&1@l5z1@lNO001He5C8xG0@np500"⟩
attribute [irreducible] finalTape195

def finalTape196 : Exact.Certificate.CompactStream.Payload := ⟨27, r"00C1&1qA:b1qB5K001Hd5C8xGKn=2"⟩
attribute [irreducible] finalTape196

private def tapes : List (CoreBlock × Exact.Certificate.CompactStream.Payload) := [
  (⟨coreTape192,passCore192⟩,finalTape192),
  (⟨coreTape193,passCore193⟩,finalTape193),
  (⟨coreTape194,passCore194⟩,finalTape194),
  (⟨coreTape195,passCore195⟩,finalTape195),
  (⟨coreTape196,passCore196⟩,finalTape196)
]

private theorem allPassed : finishBatch tapes = true := by native_decide

private theorem finalReceipt {b : CoreBlock} {t : Exact.Certificate.CompactStream.Payload} (h : (b,t) ∈ tapes) :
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

end DiskCovering.N26.Lower.B16.K9.Domain.EndBlocks.Residual.B16NineDomain
