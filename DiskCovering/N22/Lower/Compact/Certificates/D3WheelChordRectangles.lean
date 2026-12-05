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

namespace DiskCovering.N22.Certificates.D3WheelChordRectangles

open Residual.ChordRectangleCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def unpricedParameters : Parameters := ⟨1, 0, 0, (1/8), (269/2000)⟩

def unpricedDecoded : Option Tree := CompactChord.decode CompactPayload.chordUnpriced
def unpricedTree : Tree := CompactChord.treeOf unpricedDecoded
attribute [irreducible] unpricedDecoded

theorem unpriced_check : check unpricedParameters unpricedTree = true := by
  apply CompactChord.accepted_check (t := unpricedDecoded)
  native_decide

def singleEarParameters : Parameters := ⟨1, 0, (5/4), (1/8), (1879/10000)⟩

def singleEarDecoded : Option Tree := CompactChord.decode CompactPayload.chordSingleEar
def singleEarTree : Tree := CompactChord.treeOf singleEarDecoded
attribute [irreducible] singleEarDecoded

theorem singleEar_check : check singleEarParameters singleEarTree = true := by
  apply CompactChord.accepted_check (t := singleEarDecoded)
  native_decide

def doubleEarParameters : Parameters := ⟨1, 0, (11/4), (1/8), (757/2500)⟩

def doubleEarDecoded : Option Tree := CompactChord.decode CompactPayload.chordDoubleEar
def doubleEarTree : Tree := CompactChord.treeOf doubleEarDecoded
attribute [irreducible] doubleEarDecoded

theorem doubleEar_check : check doubleEarParameters doubleEarTree = true := by
  apply CompactChord.accepted_check (t := doubleEarDecoded)
  native_decide

def farEarParameters : Parameters := ⟨1, 0, (3/5), (1/8), (299/2000)⟩

def farEarDecoded : Option Tree := CompactChord.decode CompactPayload.chordFarEar
def farEarTree : Tree := CompactChord.treeOf farEarDecoded
attribute [irreducible] farEarDecoded

theorem farEar_check : check farEarParameters farEarTree = true := by
  apply CompactChord.accepted_check (t := farEarDecoded)
  native_decide

def farFanParameters : Parameters := ⟨1, 0, (4/5), (1/8), (1591/10000)⟩

def farFanDecoded : Option Tree := CompactChord.decode CompactPayload.chordFarFan
def farFanTree : Tree := CompactChord.treeOf farFanDecoded
attribute [irreducible] farFanDecoded

theorem farFan_check : check farFanParameters farFanTree = true := by
  apply CompactChord.accepted_check (t := farFanDecoded)
  native_decide

def farOtherParameters : Parameters := ⟨1, 0, (15/8), (1/8), (1171/5000)⟩

def farOtherDecoded : Option Tree := CompactChord.decode CompactPayload.chordFarOther
def farOtherTree : Tree := CompactChord.treeOf farOtherDecoded
attribute [irreducible] farOtherDecoded

theorem farOther_check : check farOtherParameters farOtherTree = true := by
  apply CompactChord.accepted_check (t := farOtherDecoded)
  native_decide

end DiskCovering.N22.Certificates.D3WheelChordRectangles
