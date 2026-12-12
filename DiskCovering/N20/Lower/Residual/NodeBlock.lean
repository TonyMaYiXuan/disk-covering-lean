module

public import DiskCovering.N20.Lower.Residual.RawData
public import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section

namespace DiskCovering.N20.Lower.Residual.Forest

open DiskCovering.Exact.Certificate.CompactStream Exact.Certificate.IndexedBlocks

def decodeNodeBlock (p : Payload) : Option (List RawNode) :=
  parse p (readList readRawNode)

def nodeBlock (p : Payload) (count : Nat)
    (h : ((decodeNodeBlock p).map List.length) = some count) :
    DecodedBlock decodeNodeBlock := by
  refine ⟨p, (decodeNodeBlock p).getD [], rfl, ?_⟩
  cases hd : decodeNodeBlock p with
  | none => simp [hd] at h
  | some _ => simp

end DiskCovering.N20.Lower.Residual.Forest
