module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block000
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block001
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block002
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block001
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block002
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block000
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block001
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block002
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block001
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block002
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block001
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 96

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Block001.signatures,
  .extra PhaseExtra.Wide.Block001.signatures,
  .extra PhaseExtra.Block002.signatures,
  .extra PhaseExtra.Wide.Block002.signatures,
  .main PhaseArea.Block000.shapes PhaseArea.Block000.publication.val PhaseArea.Block000.publication.property]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2492, r"00C1&0RR)c1q1?EGgAi!LI6fX]tEzim9JdvDlaN+9BGDcZ#d1yPS4d!(+hyf0W%tAQ0)ED.)9ERKtT4,wIl-jP4Iz]fdK*?Fh&RmVs6j%T5MGWKsZ@,i?@u,[BXq;hzEs$tg?rlULYHODN;WU+QI-(MN6CR6.#0&LOt8.2t;Mv9Ecm1z-p-2NC!vC2x9~3H,ByDE?%NwBJv?ngX~~H!hl:Hwznz^/:zlrYhWQC4od@g15mpd(vS^1&./+OxIlD7[7L^@jR#C]3moqJz*yx7x1kXNK+NI(k]~x69yoqxctSW3-6ONev.D!8ENml*P:V0ckMu;ePgSrE1JR%^0pRd41aLhm(G$GF19B^?fYBG5#5+kCH?L522s!ItzvcO!pxg*y(9]61fSFG(:Ubjn0R%&ra]B_sg$/.F9Z0AMAc$1,1w;[fTgU8Xv7~?i0LFh[:*wxhA:IrxgESB*P%ECMh#_rhfo4q*J$QzIO&VZbA=wW.,pzny5Cw/~QNv(-5b[L2?z-]mz:uaLr.4I-$BcmZAXSV9fgy9f=Ms%lB8dSKus)6r8DvZOt0)G9!5D=mUuH=0hEPCoDF@S#fT+o?dO8L$2rizB,K;Ps9D9gj;C&7E0J$DDAIH8LAoD~Fd,ah8AV~%MXHNVS=F0Q$AEb,%;ihE3!bQS:Tm%9W0uoaiP5jItLBsUsZPRN68z;8D5g8M&b7i6Af$*R#6Rs@lU;39K&9SWTcgN-+opo%W2^)#L1x4E:K48j%=dSt.5dJ4x0Wk^enSYd2+7_:z2]wJ(0CGBlVJF?I(g1J_,rFY&D1tU8Li*T&Z^w*nLKqwrv-&a9IDp9maWw#Jk3)Q-mV?j^y.mtb.nw6XkRK2Oryw~YN@:!lkCR9abEPIBynG^dYytDqVF37]19.8Z/9SFSPZWS-WaR)B9^y!h43T[0Xke5G0g[Wp87K;_o~6^/L$aVIfPw0lwQlc^UI-VEhrt^Bo?w^3wSdUsIDpAhb~OND2q~7Y/VTxt311cN0SH477B4T7(5ATJ&F%26#L)%.Xg,1nZJWW@)N%om0~n_+Zzo^BaR-~dG,v^CE5]HP4V&tS]q/(JkuWmV67d8Ra6cvl(2CTx$R^YrXr^r7JPB^=4(GRfHt&X*epC+R]F[:.g94y_l+YM3C3gCD0v^"⟩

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

def word054 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 9
def word055 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 9).take 5
def word056 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 14).take 6
def word057 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 20).take 5
def word060 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 25).take 1
def word061 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 26).take 1
def word062 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 27).take 1
def word067 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 28).take 8
def word068 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 36).take 5
def word069 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 41).take 2
def word070 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 43).take 1
def word071 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 44).take 3
def word072 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 47).take 2
def word073 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 49).take 1
def word077 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 50).take 1
def word078 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 51).take 8
def word079 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 59).take 3
def word080 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 62).take 1
def word081 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 63).take 7
def word082 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 70).take 6
def word084 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 76).take 2
def word085 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 78).take 3
def word087 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 81).take 2
def word088 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 83).take 1
def word089 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 84).take 5
def word090 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 89).take 2
def word091 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 91).take 3
def word093 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 94).take 2

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block001
