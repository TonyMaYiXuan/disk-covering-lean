module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block000
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block002
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block003
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block002
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block003
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block000
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block002
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block003
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block002
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block003
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block002
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 44

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Wide.Block002.signatures,
  .extra PhaseExtra.Block002.signatures,
  .extra PhaseExtra.Block003.signatures,
  .main PhaseArea.Block000.shapes PhaseArea.Block000.publication.val PhaseArea.Block000.publication.property,
  .extra PhaseExtra.Wide.Block003.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨821, r"00C1&0RRTI1q1?EGgJr%VgOS?)nx!:jt^GHIXaY^cVM)$KoBI(6DQQChWh6a0N]X09L0ZP*y+f;n=9u(x/qtb(e~1I=:.w^n%ctrM;f_B1CvFb3.;C1U_@LDpV_.74DkXtmVn407MEzU3_xR)C)00ai!%=q0Bn_4n/Wk4Ab.#134]XBAgFAj2NPqG10:Quk=!al%pgZDW&trn2TA:xAh[J;*a,+GiTiG:K:#2;uxtnwB.]PjBcE]FZPp4vyu1Sf=S@%Q0Mbc,!~sMRu:rCVwJmVHU?Y!DG~.0]oUiVH:1fa!*)Rtup$A#k5EO.SiZEcv(bnOScBeOr#nOOkuM@_t))l1Q0teeX(f]?ZlT#[U2nB)x0AvwP$uJk2fomjR]K,Ik0ZjY@H355-z%)Qj6OcF9IYYc45Eps^hyusw(Ga(S*dPQ55(9w)WQB,1g9z^IFk~nNgota&T3xHC!(KKZ17i1"⟩

@[no_expose] def decoded : Option (Array Row) := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.decodeBlock banks payload

theorem checked : DiskCovering.Exact.Certificate.IndexedBlocks.checkArrayBlock accept blockSize decoded = true := by
  native_decide

opaque checkedBlock : DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock accept blockSize :=
  DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded decoded checked

def rows : List Row := checkedBlock.rows.toList

theorem rows_checked : rows.all accept = true := by
  simpa only [rows, Array.all_toList] using checkedBlock.checked

theorem rows_length : rows.length = blockSize := by
  simpa only [rows, Array.length_toList] using checkedBlock.count

/-- The list assembler consumes the same export from packed and array blocks. -/
def checkedRows : {data : List Row // data.all accept = true} :=
  ⟨rows, rows_checked⟩

theorem row_checked (i : Fin blockSize) : accept (checkedBlock.get i) = true :=
  checkedBlock.get_check i

def tickets : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.bindAll rows rows_checked

def word094 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 1
def word096 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 1).take 1
def word097 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 2).take 1
def word098 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 3).take 1
def word099 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 4).take 1
def word100 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 5).take 1
def word102 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 6).take 1
def word104 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 7).take 3
def word105 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 10).take 1
def word106 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 11).take 1
def word108 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 12).take 6
def word109 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 18).take 1
def word110 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 19).take 2
def word111 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 21).take 2
def word112 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 23).take 1
def word113 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 24).take 1
def word114 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 25).take 1
def word116 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 26).take 1
def word117 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 27).take 2
def word118 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 29).take 1
def word120 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 30).take 1
def word122 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 31).take 1
def word125 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 32).take 1
def word127 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 33).take 2
def word128 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 35).take 3
def word129 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 38).take 2
def word133 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 40).take 2
def word134 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 42).take 2

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block002
