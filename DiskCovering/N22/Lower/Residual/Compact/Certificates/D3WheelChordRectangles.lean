module

public import DiskCovering.N22.Lower.Residual.Compact.ChordDecoder
public import DiskCovering.N22.Lower.Residual.Compact.Data.Block000
meta import DiskCovering.N22.Lower.Residual.Compact.ChordDecoder
meta import DiskCovering.N22.Lower.Residual.Compact.Data.Block000

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.Compact.Certificates.D3WheelChordRectangles

open DiskCovering.N22.Lower.Residual.Compact.ChordRectangleCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def unpricedParameters : Parameters := ⟨1, 0, 0, (1/8), (269/2000)⟩

def unpricedDecoded : Option Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.decode Data.CompactPayload.chordUnpriced
def unpricedTree : Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.treeOf unpricedDecoded
attribute [irreducible] unpricedDecoded

theorem unpriced_check : check unpricedParameters unpricedTree = true := by
  apply DiskCovering.N22.Lower.Residual.Compact.CompactChord.accepted_check (t := unpricedDecoded)
  native_decide

def singleEarParameters : Parameters := ⟨1, 0, (5/4), (1/8), (1879/10000)⟩

def singleEarDecoded : Option Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.decode Data.CompactPayload.chordSingleEar
def singleEarTree : Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.treeOf singleEarDecoded
attribute [irreducible] singleEarDecoded

theorem singleEar_check : check singleEarParameters singleEarTree = true := by
  apply DiskCovering.N22.Lower.Residual.Compact.CompactChord.accepted_check (t := singleEarDecoded)
  native_decide

def doubleEarParameters : Parameters := ⟨1, 0, (11/4), (1/8), (757/2500)⟩

def doubleEarDecoded : Option Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.decode Data.CompactPayload.chordDoubleEar
def doubleEarTree : Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.treeOf doubleEarDecoded
attribute [irreducible] doubleEarDecoded

theorem doubleEar_check : check doubleEarParameters doubleEarTree = true := by
  apply DiskCovering.N22.Lower.Residual.Compact.CompactChord.accepted_check (t := doubleEarDecoded)
  native_decide

def farEarParameters : Parameters := ⟨1, 0, (3/5), (1/8), (299/2000)⟩

def farEarDecoded : Option Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.decode Data.CompactPayload.chordFarEar
def farEarTree : Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.treeOf farEarDecoded
attribute [irreducible] farEarDecoded

theorem farEar_check : check farEarParameters farEarTree = true := by
  apply DiskCovering.N22.Lower.Residual.Compact.CompactChord.accepted_check (t := farEarDecoded)
  native_decide

def farFanParameters : Parameters := ⟨1, 0, (4/5), (1/8), (1591/10000)⟩

def farFanDecoded : Option Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.decode Data.CompactPayload.chordFarFan
def farFanTree : Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.treeOf farFanDecoded
attribute [irreducible] farFanDecoded

theorem farFan_check : check farFanParameters farFanTree = true := by
  apply DiskCovering.N22.Lower.Residual.Compact.CompactChord.accepted_check (t := farFanDecoded)
  native_decide

def farOtherParameters : Parameters := ⟨1, 0, (15/8), (1/8), (1171/5000)⟩

def farOtherDecoded : Option Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.decode Data.CompactPayload.chordFarOther
def farOtherTree : Tree := DiskCovering.N22.Lower.Residual.Compact.CompactChord.treeOf farOtherDecoded
attribute [irreducible] farOtherDecoded

theorem farOther_check : check farOtherParameters farOtherTree = true := by
  apply DiskCovering.N22.Lower.Residual.Compact.CompactChord.accepted_check (t := farOtherDecoded)
  native_decide

end DiskCovering.N22.Lower.Residual.Compact.Certificates.D3WheelChordRectangles
