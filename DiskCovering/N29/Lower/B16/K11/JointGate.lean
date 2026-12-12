module

public import DiskCovering.N29.Lower.B16.K11.JointBlocks.Group00
public import DiskCovering.N29.Lower.B16.K11.JointBlocks.Group01
public import DiskCovering.N29.Lower.B16.K11.JointBlocks.Group02
public import DiskCovering.N29.Lower.B16.K11.JointBlocks.Group03
public import DiskCovering.N29.Lower.B16.K11.JointBlocks.Group04
public import DiskCovering.N29.Lower.B16.K11.JointBlocks.Group05
public import DiskCovering.N29.Lower.B16.K11.JointBlocks.Group06
public import DiskCovering.N29.Lower.B16.K11.JointBlocks.Group07
public import DiskCovering.N29.Lower.B16.K11.JointBlocks.Group08
public import DiskCovering.N29.Lower.B16.K11.JointBlocks.Group09
public import DiskCovering.N29.Lower.B16.K11.JointBlocks.Group10
public import DiskCovering.N29.Lower.B16.K11.JointBlocks.Group11
public import DiskCovering.N29.Lower.B16.K11.JointBlocks.Group12
public import DiskCovering.N29.Lower.B16.K11.JointBlocks.Group13

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint
open Exact.Certificate.CompactData
abbrev matrixBlockCount := 70
abbrev Block := Fin matrixBlockCount
def payloadArray : Array Payload := #[
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block000.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block001.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block002.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block003.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block004.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block005.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block006.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block007.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block008.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block009.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block010.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block011.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block012.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block013.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block014.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block015.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block016.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block017.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block018.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block019.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block020.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block021.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block022.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block023.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block024.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block025.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block026.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block027.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block028.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block029.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block030.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block031.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block032.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block033.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block034.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block035.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block036.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block037.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block038.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block039.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block040.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block041.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block042.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block043.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block044.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block045.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block046.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block047.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block048.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block049.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block050.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block051.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block052.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block053.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block054.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block055.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block056.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block057.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block058.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block059.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block060.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block061.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block062.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block063.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block064.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block065.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block066.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block067.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block068.payload,
    JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block069.payload]
def payload (b : Block) : Payload := payloadArray[b.val]'(by exact b.isLt)
def sizeArray : Array Nat := #[52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,49]
def size (b : Block) : Nat := sizeArray[b.val]'(by exact b.isLt)
theorem certified (b : Block) : checkBlock (payload b) (size b) = true := by
  fin_cases b
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block000.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block001.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block002.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block003.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block004.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block005.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block006.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block007.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block008.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block009.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block010.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block011.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block012.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block013.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block014.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block015.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block016.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block017.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block018.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block019.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block020.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block021.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block022.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block023.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block024.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block025.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block026.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block027.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block028.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block029.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block030.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block031.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block032.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block033.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block034.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block035.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block036.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block037.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block038.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block039.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block040.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block041.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block042.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block043.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block044.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block045.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block046.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block047.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block048.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block049.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block050.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block051.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block052.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block053.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block054.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block055.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block056.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block057.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block058.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block059.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block060.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block061.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block062.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block063.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block064.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block065.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block066.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block067.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block068.checked
  · exact JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block069.checked

def atRow (b : Block) (j : Nat) : Option K10.Classification.SixteenRingCore.TenJoint.Row :=
  (parse (payload b) readRows).bind (fun rs => rs[j]?)

theorem atRow_checked (b : Block) (j : Nat) (row : K10.Classification.SixteenRingCore.TenJoint.Row) (hit : atRow b j = some row) :
    K10.Classification.SixteenRingCore.TenJoint.checkRow row = true := by
  unfold atRow at hit
  cases read : parse (payload b) readRows with
  | none => simp [read] at hit
  | some rs =>
    have h : rs[j]? = some row := by simpa only [read,Option.bind_some] using hit
    exact checked_row (certified b) read (List.mem_of_getElem? h)

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint
