module

public import DiskCovering.N22.Lower.Residual.Compact.ChordDecoder
public import DiskCovering.N22.Lower.Residual.Compact.Data.Block000
meta import DiskCovering.N22.Lower.Residual.Compact.ChordDecoder
meta import DiskCovering.N22.Lower.Residual.Compact.Data.Block000

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.Compact.Certificates.FullWheelChordRectangles

open DiskCovering.N22.Lower.Residual.Compact.ChordRectangleCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def eightParameters : Parameters := ⟨1, 0, (77/50), (1/5), (1889/10000)⟩

def eightDecoded : Option Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.decode Data.CompactPayload.chordEight
def eightTree : Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.treeOf eightDecoded
attribute [irreducible] eightDecoded

theorem eight_check : check eightParameters eightTree = true := by
  apply DiskCovering.N22.Lower.Residual.Compact.CompactChord.accepted_check (t := eightDecoded)
  native_decide

def sevenSingleParameters : Parameters := ⟨1, 0, (3/2), (7/50), (101/500)⟩

def sevenSingleDecoded : Option Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.decode Data.CompactPayload.chordSevenSingle
def sevenSingleTree : Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.treeOf sevenSingleDecoded
attribute [irreducible] sevenSingleDecoded

theorem sevenSingle_check : check sevenSingleParameters sevenSingleTree = true := by
  apply DiskCovering.N22.Lower.Residual.Compact.CompactChord.accepted_check (t := sevenSingleDecoded)
  native_decide

def sevenRepeatParameters : Parameters := ⟨(3/5), (7/10), (3/2), (7/25), (53/200)⟩

def sevenRepeatDecoded : Option Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.decode Data.CompactPayload.chordSevenRepeat
def sevenRepeatTree : Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.treeOf sevenRepeatDecoded
attribute [irreducible] sevenRepeatDecoded

theorem sevenRepeat_check : check sevenRepeatParameters sevenRepeatTree = true := by
  apply DiskCovering.N22.Lower.Residual.Compact.CompactChord.accepted_check (t := sevenRepeatDecoded)
  native_decide

end DiskCovering.N22.Lower.Residual.Compact.Certificates.FullWheelChordRectangles
