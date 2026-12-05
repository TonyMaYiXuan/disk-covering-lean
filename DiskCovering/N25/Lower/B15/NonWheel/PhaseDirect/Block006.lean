module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block000
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block006
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block007
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block008
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block005
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block006
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block007
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block000
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block006
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block007
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block008
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block005
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block006
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block007
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block006

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 126

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Block006.signatures,
  .extra PhaseExtra.Wide.Block005.signatures,
  .main PhaseArea.Block000.shapes PhaseArea.Block000.publication.val PhaseArea.Block000.publication.property,
  .extra PhaseExtra.Block007.signatures,
  .extra PhaseExtra.Wide.Block006.signatures,
  .extra PhaseExtra.Wide.Block007.signatures,
  .extra PhaseExtra.Block008.signatures]

private def payload : CompactData.Payload := ⟨3055,
    "3i 77 9 0 1 2 0 2 9 0 6 7 0 6 9 0 7 8 2 3 9 3 4 9 4 5 9 5 @f,3 0 m @w,4 @t,a 1 2 9 @w,e n 77 5 @n,3 0 7 @h,7 6 7 @k,3 o @k,3 8 @h,a 7 8 @k,3 p 78 \
      6 @2w,6 @1r,e q 78 @2n,u r 78 @2n,i s @k,3 @2n,g t 7a 0 0 0 u 7b 4 @2s,6 @16,7 1 h 7b 5 @2m,4 @1t,5 @k,8 i @k,6 8 @1q,b 1 j 7b 7 0 3 @k,4 3 4 5 \
      3 @2g,c 1 k 7c @7z,8 8 @4a,d @w,7 2 e @w,4 @2q,7 @59,f @32,4 2 f 7c @5c,h 1 l @k,3 @5c,f 1 m 7c 4 @3g,c 0 1 n 7d @6x,i v @k,3 @1l,f 3 0 7d @1l,f \
      o 7g 5 2 3 4 2 @3q,c 1 p 7h @k,h 3 1 @k,4 @4u,e 3 2 7h 6 @39,6 @n,d 1 q @n,3 @7w,4 @50,f r 7i 2 @k,6 0 3 3 7j 4 @22,e 4 7k 2 @2m,6 0 3 5 7l \
      @83,u g 7l 4 @t,3 @dw,a 3 6 7m 3 0 1 @17,7 0 3 7 7m 0 0 1 s 7n @1w,t 3 8 7n 3 @4w,b t 7o @7o,e 3 9 @h,4 @1c,c a 7o @85,i u 7p @4o,u h @w,6 8 \
      @t,3 3 1 @ej,j i 7p @2t,f b 7p @2t,i v 7q @k,h 4 0 7r @3d,u j @w,6 @3d,p k @w,4 @is,5 @1v,5 @2o,8 6 4 @3s,7 c 7r @ke,n 3 d @1m,7 3 @w,4 @e1,i 4 \
      1 @2i,m @w,9 2 7r @r9,7 @w,8 @n,6 3 @1j,9 @mt,4 @3y,d @3b,4 4 4 @1j,9 @p2,c 4 5 @1j,4 @3v,a 1 2 3 @3y,e 6 @5k,3 @88,a @7f,4 @q,8 7 @8y,g @4o,f 8 \
      @9u,j @f4,b 4 9 @2i,d @8s,b 4 a @ak,a @2f,g @50,5 b @1m,6 @9o,i 4 c @6d,4 @q,4 @70,e d 7r 4 @ng,6 @h,8 e 7s @v6,u l @w,4 @e6,r m 7s 7 @121,8 \
      @e0,f e @q,3 @e0,m f @38,9 @c8,8 @2f,5 @6u,9 f 7s @10k,4 @7e,e g 7s @t8,9 @8r,c h @n,a @aa,c i @n,3 @7p,j j 7s @lb,i k 7t @sg,4 @6z,9 0 3 g 7t 1 \
      @8,4 4 l 7u @62,6 @er,4 @nu,e h 7u @5c,l @w,9 i @1m,7 @ei,h 3 j 7u @62,9 @k,9 k 7u 5 @h8,g 3 l 7v @ka,d @4s,8 m 7v @ka,i @68,c n 7v @3d,5 @10t,i \
      4 o @q,4 @jh,l p @2z,4 @hp,a @n,8 q @n,3 @9l,j r @20,3 @ek,5 @2q,h s @1d,3 @ab,j t 7w 3 @4q,6 @60,5 m 7w 0 0 4 u 7y @9l,o n @q,7 @s1,d @q,5 o \
      @q,b @1ib,d 3 p @q,8 @g7,g 3 q @q,4 @1jx,j 0 3 r @q,6 @q9,e @1g,5 s @q,g @mk,7 0 3 t 7y @br,i u 7y @b4,u v 7y @p1,7 1 2 @k,7 4 9 9 0 5 0 7y \
      @1ft,6 @pl,b 5 1 7z @1pd,k 3 v 7z @1pd,t 6 0 7z @1ig,h 6 1 7z 2 @2k,6 0 6 2 7z @bz,4 @4b,j 5 2 80 @130,b @fl,i 6 3 @w,7 @1w9,n 6 4 80 @bv,d \
      @3j,b 5 @1m,9 @3e,l 6 6 @w,4 @3b,7 @g9,j 6 7 @w,4 @6r,r 8 80 @j5,a @3b,b 9 @1j,6 @10r,o 6 a @4x,3 @19j,l 6 b @1m,a @yr,k 5 3 81 @10j,u n @w,4 \
      @1fl,r o 81 7 @91,n c @2i,7 @1dt,n 5 4 @1m,3 @9x,l 5 5 @1m,4 @1bh,q 5 6 @44,d @5z,g 0 5 7 @50,g @x5,e 5 8 @3e,3 @ft,m 9 81 @1vy,k 5 a 82 @11j,e \
      6 d 82 @kl,4 @h,9 @11,5 b"⟩

@[no_expose] def decoded : Option (Array Row) := Codec.decodeBlock banks payload

theorem checked : IndexedBlocks.checkArrayBlock accept blockSize decoded = true := by
  native_decide

opaque checkedBlock : IndexedBlocks.CheckedArrayBlock accept blockSize :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded decoded checked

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

def tickets : List PhaseDirect.Ticket := PhaseDirect.bindAll rows rows_checked

def word259 : List PhaseDirect.Ticket := (tickets.drop 0).take 4
def word260 : List PhaseDirect.Ticket := (tickets.drop 4).take 4
def word262 : List PhaseDirect.Ticket := (tickets.drop 8).take 1
def word263 : List PhaseDirect.Ticket := (tickets.drop 9).take 4
def word264 : List PhaseDirect.Ticket := (tickets.drop 13).take 5
def word265 : List PhaseDirect.Ticket := (tickets.drop 18).take 3
def word268 : List PhaseDirect.Ticket := (tickets.drop 21).take 1
def word269 : List PhaseDirect.Ticket := (tickets.drop 22).take 4
def word270 : List PhaseDirect.Ticket := (tickets.drop 26).take 1
def word271 : List PhaseDirect.Ticket := (tickets.drop 27).take 1
def word272 : List PhaseDirect.Ticket := (tickets.drop 28).take 1
def word273 : List PhaseDirect.Ticket := (tickets.drop 29).take 2
def word274 : List PhaseDirect.Ticket := (tickets.drop 31).take 2
def word275 : List PhaseDirect.Ticket := (tickets.drop 33).take 2
def word276 : List PhaseDirect.Ticket := (tickets.drop 35).take 3
def word277 : List PhaseDirect.Ticket := (tickets.drop 38).take 4
def word278 : List PhaseDirect.Ticket := (tickets.drop 42).take 1
def word279 : List PhaseDirect.Ticket := (tickets.drop 43).take 18
def word280 : List PhaseDirect.Ticket := (tickets.drop 61).take 10
def word281 : List PhaseDirect.Ticket := (tickets.drop 71).take 2
def word282 : List PhaseDirect.Ticket := (tickets.drop 73).take 5
def word283 : List PhaseDirect.Ticket := (tickets.drop 78).take 8
def word284 : List PhaseDirect.Ticket := (tickets.drop 86).take 2
def word286 : List PhaseDirect.Ticket := (tickets.drop 88).take 11
def word287 : List PhaseDirect.Ticket := (tickets.drop 99).take 5
def word288 : List PhaseDirect.Ticket := (tickets.drop 104).take 10
def word289 : List PhaseDirect.Ticket := (tickets.drop 114).take 10
def word290 : List PhaseDirect.Ticket := (tickets.drop 124).take 2

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block006
