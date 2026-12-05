module

public import DiskCovering.N22.Lower.Compact.ChordDecoder
public import DiskCovering.N22.Lower.Compact.Data.Block000
meta import DiskCovering.N22.Lower.Compact.ChordDecoder
meta import DiskCovering.N22.Lower.Compact.Data.Block000
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N22.Lower.Residual.ScalarPointCertificate
meta import DiskCovering.N22.Lower.Compact.Residual.RectanglePrimitives
meta import DiskCovering.N22.Lower.Compact.Tables
meta import DiskCovering.N22.Lower.Compact.Residual.ChordRectangleCertificate

@[expose] public section

namespace DiskCovering.N22.Certificates.FullWheelChordRectangles

open Residual.ChordRectangleCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def eightParameters : Parameters := ⟨1, 0, (77/50), (1/5), (1889/10000)⟩

def eightDecoded : Option Tree := CompactChord.decode CompactPayload.chordEight
def eightTree : Tree := CompactChord.treeOf eightDecoded
attribute [irreducible] eightDecoded

theorem eight_check : check eightParameters eightTree = true := by
  apply CompactChord.accepted_check (t := eightDecoded)
  native_decide

def sevenSingleParameters : Parameters := ⟨1, 0, (3/2), (7/50), (101/500)⟩

def sevenSingleDecoded : Option Tree := CompactChord.decode CompactPayload.chordSevenSingle
def sevenSingleTree : Tree := CompactChord.treeOf sevenSingleDecoded
attribute [irreducible] sevenSingleDecoded

theorem sevenSingle_check : check sevenSingleParameters sevenSingleTree = true := by
  apply CompactChord.accepted_check (t := sevenSingleDecoded)
  native_decide

def sevenRepeatParameters : Parameters := ⟨(3/5), (7/10), (3/2), (7/25), (53/200)⟩

def sevenRepeatDecoded : Option Tree := CompactChord.decode CompactPayload.chordSevenRepeat
def sevenRepeatTree : Tree := CompactChord.treeOf sevenRepeatDecoded
attribute [irreducible] sevenRepeatDecoded

theorem sevenRepeat_check : check sevenRepeatParameters sevenRepeatTree = true := by
  apply CompactChord.accepted_check (t := sevenRepeatDecoded)
  native_decide

end DiskCovering.N22.Certificates.FullWheelChordRectangles
