module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block004
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block030
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block031
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block032
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block033
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block034
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block004
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block030
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block031
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block032
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block033
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block034
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block016

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 117

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Block030.signatures,
  .extra PhaseExtra.Wide.Block032.signatures,
  .extra PhaseExtra.Block031.signatures,
  .extra PhaseExtra.Wide.Block033.signatures,
  .main PhaseArea.Block004.shapes PhaseArea.Block004.publication.val PhaseArea.Block004.publication.property,
  .extra PhaseExtra.Wide.Block034.signatures]

private def payload : CompactData.Payload := ⟨2650,
    "39 fu 5 2 3 9 3 4 9 4 5 9 5 6 9 6 7 9 0 0 d fu 0 0 1 9 fv 7 0 1 2 0 2 9 0 7 8 0 7 9 2 3 4 2 4 @v,6 e fv 4 @v,3 @n,6 @h,5 f @17,3 3 @h,7 @22,e g \
      fv 5 @q,4 8 @h,7 7 8 @k,3 h @k,3 8 @28,a @k,5 i fv 3 2 3 9 5 6 7 5 @1i,4 j fv 2 @e,3 @1t,5 k fv 6 @30,4 8 9 1 2 3 1 @k,5 @1c,4 1 a fw @5,3 9 0 6 \
      7 0 6 @3c,4 1 2 9 @5h,8 6 4 @i,3 0 l fw @q,3 @t,7 @67,c 0 0 m fw @6o,c @34,6 n fw @3i,4 @k,3 @37,5 o fw 2 @6x,7 1 b @2v,7 8 0 6 9 @2s,f 6 7 8 0 \
      1 c @w,6 @6x,5 @w,5 @5w,4 @w,8 @r,3 d @w,g 9 3 4 5 3 @3d,9 1 e fw 3 @66,8 @e,3 f @e,5 @b,3 @4p,4 1 g fx @ao,6 3 @8x,h p fx 4 @be,c 0 0 q fx 5 \
      @h,9 @93,5 @k,3 r fx 9 @k,7 @a4,8 @bb,9 @1x,5 s @2n,7 @w,6 @42,7 @q,5 t @26,9 8 @9c,9 u fx 6 @k,4 @34,5 @db,b v @2t,4 @4h,5 @6b,7 3 @e7,d 2 0 \
      @2t,4 @5d,7 @t,3 @3j,a 2 1 @q,4 @7u,d @7o,7 2 2 @3j,4 @q,7 @20,8 3 @k,8 @17,8 @k,3 4 @1u,6 @8s,5 @5d,d 2 5 @80,4 @n,4 @5a,7 2 6 @1r,3 @6e,7 \
      @3l,9 7 fx @l4,f 8 0 2 8 @6e,4 @h9,i h @28,3 @ap,7 8 6 @h,4 i fy 3 @go,9 0 2 9 fy @fy,b 2 a fy 1 @e,3 0 1 j fz 5 @ho,g 2 b fz @s,6 k g0 6 @b7,j \
      1 l g3 4 @h,e m g4 @h,f n g5 5 @g1,8 @k,9 o g5 @11,f p g6 @3e,4 @bt,d 1 q g6 @11,f r g7 @h,f s g9 @h,f t ga @1z,i u ga @11,f v gb 5 0 1 8 1 \
      @in,c 3 0 gd @hm,c @ky,9 @ai,9 c gd @5h,h 3 1 gd @2h,e 3 2 ge @h,f 3 gf @8k,k 3 4 gg @31,f @ov,a @w,4 4 @w,5 @pu,i @5u,8 4 5 gg @i0,f @yu,8 2 d \
      @2i,9 @zk,7 @yj,e 3 5 gg @mf,7 @1g,a 3 6 @1g,4 @it,4 1 @ol,a @3y,b 3 7 gg 6 @w,9 @5h,b 8 @3p,6 @jv,7 @108,b 3 9 @2t,4 @vv,a @2t,5 a gg 4 @io,6 \
      @h,8 b gg @jv,9 @vu,8 3 c gg @9x,i d gh @bx,h 2 e gh @jv,4 @155,7 2 f gh @9x,9 @53,b 2 g gh 7 @ue,m 3 e gh 6 @q,3 @2y,h f gi @ae,u 6 gi 7 @192,c \
      @tu,b h @1m,4 @ae,r g @w,4 8 @74,6 1 @3e,4 @41,f h gi @sc,4 @1d,b i gi @fs,l j gj @bu,c @5e,h 4 7 @w,4 @5e,r 8 @w,g @1v,d 0 4 9 gj 7 @a4,6 @lb,h \
      i @1m,4 @6a,r k @1m,4 @133,9 @50,c l @50,g @w,f m gj @xr,5 @44,8 @29,8 n @n,3 @1i3,7 @4i,b 3 o @n,3 @cb,j p gj 6 @gu,9 @46,b q gj 5 @78,g 3 r gk \
      @os,t 2 j @w,d @as,i s gk @i8,5 @5s,5 @k,8 t @1g,4 @ln,d @1g,e u gk 4 @l3,6 @e,3 1 9 @h,3 v gk 4 @3a,d 5 0 gl @p0,t 2 k gl @1d,f 1 @h,4 @2s,b 5 \
      2 gm @e4,u a gm @ji,o l @1m,4 @d8,q 5 3 @w,4 @ji,q 5 4 gm @ji,e 5 5 gm @ji,k 5 6 gn @4i,u b gn @14s,h 5 7 gn @23,l 8 gn 5 @3r,h 9 go @4n,t 2 m \
      go @1g,i a gp @92,f b"⟩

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

def word570 : List PhaseDirect.Ticket := (tickets.drop 0).take 2
def word571 : List PhaseDirect.Ticket := (tickets.drop 2).take 8
def word572 : List PhaseDirect.Ticket := (tickets.drop 10).take 10
def word573 : List PhaseDirect.Ticket := (tickets.drop 20).take 18
def word574 : List PhaseDirect.Ticket := (tickets.drop 38).take 3
def word575 : List PhaseDirect.Ticket := (tickets.drop 41).take 2
def word576 : List PhaseDirect.Ticket := (tickets.drop 43).take 1
def word579 : List PhaseDirect.Ticket := (tickets.drop 44).take 1
def word580 : List PhaseDirect.Ticket := (tickets.drop 45).take 1
def word581 : List PhaseDirect.Ticket := (tickets.drop 46).take 2
def word582 : List PhaseDirect.Ticket := (tickets.drop 48).take 2
def word583 : List PhaseDirect.Ticket := (tickets.drop 50).take 1
def word585 : List PhaseDirect.Ticket := (tickets.drop 51).take 1
def word586 : List PhaseDirect.Ticket := (tickets.drop 52).take 2
def word587 : List PhaseDirect.Ticket := (tickets.drop 54).take 1
def word589 : List PhaseDirect.Ticket := (tickets.drop 55).take 3
def word590 : List PhaseDirect.Ticket := (tickets.drop 58).take 1
def word591 : List PhaseDirect.Ticket := (tickets.drop 59).take 1
def word592 : List PhaseDirect.Ticket := (tickets.drop 60).take 12
def word593 : List PhaseDirect.Ticket := (tickets.drop 72).take 5
def word594 : List PhaseDirect.Ticket := (tickets.drop 77).take 6
def word595 : List PhaseDirect.Ticket := (tickets.drop 83).take 12
def word596 : List PhaseDirect.Ticket := (tickets.drop 95).take 6
def word597 : List PhaseDirect.Ticket := (tickets.drop 101).take 3
def word598 : List PhaseDirect.Ticket := (tickets.drop 104).take 6
def word599 : List PhaseDirect.Ticket := (tickets.drop 110).take 4
def word600 : List PhaseDirect.Ticket := (tickets.drop 114).take 2
def word601 : List PhaseDirect.Ticket := (tickets.drop 116).take 1

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block016
