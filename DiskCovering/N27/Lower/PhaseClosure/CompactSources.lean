module

public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block000
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block000
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block001
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block001
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block002
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block002
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block003
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block003
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block004
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block004
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block005
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block005
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block006
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block006
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block007
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block007
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block008
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block008
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block009
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block009
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block010
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block010
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block011
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block011
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block012
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block012
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block013
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block013
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block014
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block014
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block015
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block015
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block016
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block016
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block017
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block017
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block018
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block018
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block019
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSources.Parts.Block019
public import DiskCovering.N27.Lower.PhaseClosure.CompactSourcesFormat
meta import DiskCovering.N27.Lower.PhaseClosure.CompactSourcesFormat

@[expose] public section

namespace DiskCovering.N27.PhaseClosure.CompactSources
open Residual CompactSourcesFormat
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def code : String := String.join [
  Parts.Block000.code,
  Parts.Block001.code,
  Parts.Block002.code,
  Parts.Block003.code,
  Parts.Block004.code,
  Parts.Block005.code,
  Parts.Block006.code,
  Parts.Block007.code,
  Parts.Block008.code,
  Parts.Block009.code,
  Parts.Block010.code,
  Parts.Block011.code,
  Parts.Block012.code,
  Parts.Block013.code,
  Parts.Block014.code,
  Parts.Block015.code,
  Parts.Block016.code,
  Parts.Block017.code,
  Parts.Block018.code,
  Parts.Block019.code
]
def parsed : Option Store := CompactSourcesFormat.decode code
def actual : Store := parsed.getD default
attribute [irreducible] code parsed actual
theorem format_checked : parsed.isSome = true := by native_decide

def firstData (i : Fin 847) : Data := familySource actual actual.first i.val
def firstAuxiliary (i : Fin 847) : Data := familyAuxiliary actual actual.first i.val
def secondData (i : Fin 2508) : Data := familySource actual actual.second i.val
def secondAuxiliary (i : Fin 2508) : Data := familyAuxiliary actual actual.second i.val
def prefixData (i : Fin 1155) : Data := familySource actual actual.prefix i.val
def prefixAuxiliary (i : Fin 1155) : Data := familyAuxiliary actual actual.prefix i.val
def wheelData (i : Fin 6) : Data := familySource actual actual.wheel i.val
def wheelAuxiliary (i : Fin 6) : Data := familyAuxiliary actual actual.wheel i.val
def supportData (i : Fin 194) : Data := source actual (actual.support[i.val]?.getD actual.sources.size)
def supportAuxiliary (i : Fin 194) : Data := supportData i
def prefixIsMoment (i : Fin 1155) : Bool := actual.prefixMoment[i.val]?.getD false
def ordinary16Keys : Array (Nat × Nat) := actual.ordinary16
def ordinary17Keys : Array (Nat × Nat) := actual.ordinary17
def index16 : Array Nat := keyIndex actual.sources.size actual.ordinary16
def index17 : Array Nat := keyIndex actual.sources.size actual.ordinary17
def ordinaryData (owners key : Nat) : Option Data :=
  if owners = 16 then indexedSource actual.sources index16 key
  else if owners = 17 then indexedSource actual.sources index17 key else none
theorem ordinary16_some_lt (key : Nat) (d : Data)
    (h : ordinaryData 16 key = some d) : key < index16.size := by
  rw [ordinaryData, ite_eq_left rfl] at h
  exact indexedSource_some_lt actual.sources index16 key d h
theorem ordinary17_some_lt (key : Nat) (d : Data)
    (h : ordinaryData 17 key = some d) : key < index17.size := by
  rw [ordinaryData, ite_eq_right (by decide), ite_eq_left rfl] at h
  exact indexedSource_some_lt actual.sources index17 key d h
theorem original_key_binding :
    actual.ordinary16.toList.all (fun row => decide (ordinaryData 16 row.1 = actual.sources[row.2]?)) = true ∧
    actual.ordinary17.toList.all (fun row => decide (ordinaryData 17 row.1 = actual.sources[row.2]?)) = true ∧
    (actual.ordinary16.toList.map Prod.fst).Nodup ∧ (actual.ordinary17.toList.map Prod.fst).Nodup := by native_decide

end DiskCovering.N27.PhaseClosure.CompactSources
