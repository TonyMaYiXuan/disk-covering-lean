module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block000
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block005
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block006
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block004
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block005
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block000
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block005
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block006
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block004
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block005
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block005
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 59

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Wide.Block004.signatures,
  .extra PhaseExtra.Block005.signatures,
  .extra PhaseExtra.Wide.Block005.signatures,
  .extra PhaseExtra.Block006.signatures,
  .main PhaseArea.Block000.shapes PhaseArea.Block000.publication.val PhaseArea.Block000.publication.property]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨1214, r"00C1&0RRcU1q1?EGeijpQUFs!Y25$,sXCOl?~~hW%V#HQ]jtfB2ji2m,7)~l!~/@=b8T3=Odu9ESw77GI1dwTzRnNZ=1O(-?O;!^0g;9ICR:xSO^t=Fc8),pAi5pf@8;kqY#/681EAne1Q1I)7CsPK;7;iH$u[_)0s@JSK*N^H0BHn3.iXksYi^9@8hn5to3!L0A,o7hm+*Hqg6X~M,=1L6F5LheXaoefe_;h)y:)-zm---SAcsZs[,lh:Kq!^=3OcFjDC=g$Q;kjx3^YYf0DR!s1rxIAS/)Ck=3NPP-Q&S7o@1sdGE+DV^4XX@S(X50cnOz#!O8iz2p9%EgE/F7X^J1e=2j+d2t*A+n^)oRAS?f@Q,A9HfXO96!,N9CgMcy!1foyXWCJ7-!^VfN1LTq&K5%Z3/iQ/UC?:/yfcS(a.L.%L1UZEZ;#W/M=gWQ2^8^dsohk(*NhAgZU/^!qK0sh$nHnHm@#y)(xKjeXT]f/!l3WUn[E,a0z#z6/f)rqa:CvDgKn[#60R6mV[*[ce[PLFSLIeZ)CPDBs0q_w#pZ$yLKwl=(C;Grk#0B$xpXOc&K^dtG74XA60QrV*Gvot,U@KxSJD?X_qw7R-9togN&;nXKh:!!s4uK"⟩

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

def word217 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 1
def word218 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 1).take 4
def word219 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 5).take 7
def word221 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 12).take 1
def word222 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 13).take 1
def word223 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 14).take 1
def word224 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 15).take 1
def word225 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 16).take 1
def word228 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 17).take 1
def word232 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 18).take 1
def word233 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 19).take 1
def word234 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 20).take 1
def word235 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 21).take 1
def word236 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 22).take 2
def word237 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 24).take 1
def word239 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 25).take 1
def word243 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 26).take 1
def word244 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 27).take 1
def word246 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 28).take 1
def word249 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 29).take 2
def word250 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 31).take 6
def word251 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 37).take 8
def word252 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 45).take 2
def word253 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 47).take 2
def word254 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 49).take 2
def word255 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 51).take 1
def word257 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 52).take 2
def word258 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 54).take 5

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block005
