module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block001
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block010
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block011
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block010
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block011
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block012
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block001
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block010
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block011
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block010
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block011
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block012
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block008

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 107

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Block010.signatures,
  .extra PhaseExtra.Wide.Block010.signatures,
  .main PhaseArea.Block001.shapes PhaseArea.Block001.publication.val PhaseArea.Block001.publication.property,
  .extra PhaseExtra.Wide.Block011.signatures,
  .extra PhaseExtra.Block011.signatures,
  .extra PhaseExtra.Wide.Block012.signatures]

private def payload : CompactData.Payload := ⟨2660,
    "2z 92 6 0 1 2 0 2 9 0 7 8 0 7 9 5 6 9 6 7 9 0 0 5 92 7 0 1 @k,7 1 2 3 1 3 @q,9 6 @q,d 9 2 @q,a 7 92 4 @1x,8 7 5 @h,4 8 @17,3 8 @y,3 4 2 4 9 4 5 \
      @n,7 7 8 @q,3 9 @17,3 8 9 3 4 5 3 5 @h,6 a @h,7 @14,4 @h,5 b 92 5 @1l,b @2p,5 1 h 93 1 2 3 @s,3 c 94 @8,6 d 95 6 @35,6 @1k,6 @13,8 i 96 @5,3 \
      @4i,d @w,d 2 f 96 7 @6r,5 3 0 @q,f 0 e @q,7 @1g,h 1 j 98 @q,9 @45,f k @q,4 @2w,6 @q,f l 98 @7k,7 @23,6 0 1 m 9a @5,3 @a4,5 @7q,4 @2q,d @6s,4 2 g \
      @w,4 @55,r h 9a 4 @4w,e f 9a 5 @11,b @ad,5 1 n 9b @3a,4 @k,3 0 9 9 6 9 @h,3 o 9b @1i,4 6 7 8 @h,8 p 9c 4 @1i,8 6 4 6 @h,3 q 9c @1z,c @1l,4 0 1 r \
      9d @3w,u i @w,4 @91,7 @ca,9 @5o,a 0 g @w,7 9 0 6 7 0 6 @21,4 @2r,d 0 h @w,4 @1p,7 1 2 3 @1s,f a 0 3 0 0 3 1 0 4 0 0 4 @6,3 2 0 5 0 0 5 1 0 8 0 0 \
      8 @6,3 2 0 @3i,5 @1q,p @s,3 0 0 1 1 @1w,7 @1n,f j @3d,v @1n,c @3j,9 @1q,9 k @3d,17 @59,f l 9d @j2,k 0 m 9d @hg,l 8 0 1 s @1d,3 @gq,7 @8q,b 1 t \
      9d 5 @3h,f 0 1 u 9e @by,5 @n,4 @20,g 6 @gq,4 j @w,4 @by,8 @3p,j n @w,7 @by,o o @1s,c @dq,i 1 v 9e @5h,7 @2l,6 @1p,9 0 3 0 @2i,9 @sq,d @1m,8 3 1 \
      @1m,9 @lw,b @q,5 2 @5w,6 @41,8 @7c,g 3 3 @1m,4 @iq,j 0 3 4 9e 5 @8p,5 @xj,4 @k,8 5 @1a,3 @4c,7 @pz,e 3 6 9e 5 @cq,f 0 3 7 9e 5 @b0,d 9 @k,3 8 9f \
      @6c,a @7y,e p @q,4 @34,d @9k,8 q 9f @qa,9 @103,6 r 9f 9 0 1 @3u,4 @1a,6 1 @ax,f 3 9 9f @f9,4 @6k,h a 9f @pu,h 3 b 9h 5 @40,6 @qv,6 @34,5 s @k,a \
      @3o,9 t @k,4 @82,4 @14,b u @k,a @14,9 v @k,7 @5i,7 @3z,5 c 9i 4 @8,4 9 9 2 9 9 4 @39,4 d 9j @h,f e 9k 3 @9e,6 @n,4 4 0 9k @d,3 @b,6 1 9l 5 @a9,6 \
      @e,3 @19,8 f 9m @fb,d @3h,a 4 2 9m @ks,4 @n,h 3 9m 3 @52,a 4 4 9m @l6,4 @g0,e g 9n @6q,h 4 5 9n 4 0 1 @h,c 6 @11,3 @2j,7 @25,9 7 @k,3 @25,4 @h,7 \
      @25,4 4 8 9o 0 0 4 9 9p 3 @2a,6 @76,5 h 9q @j,3 a 9r 1 @1g,5 b 9s @1f1,5 @4m,f 3 i @n,6 @4b,g j 9s @hf,7 @gv,h k @1d,3 @1x,e 2 @7z,4 l @1d,3 \
      @uv,k 0 3 m @1d,3 @2n,e @1d,5 n 9t @145,u k 9t @dj,h 4 c @k,4 @8h,e 3 o 9t @gv,6 @1hr,4 @k,8 p 9u @1bh,u l @w,4 @3g,r m @1s,9 @on,l 4 d 9u @s9,a \
      @2i,d 4 e @q,4 @2i,a @1g,b f @38,6 @yv,7 @ul,h 4 g @38,g @ny,f q 9v @50,u n @w,4 @50,r h 9v @4a,o i @q,4 @1n8,k 3 r 9v @a8,i s @1a,4 @17,4 @ey,h \
      t @4i,6 @6a,o 3 u @3m,5 @vf,j 3 v 9w @c0,u o @w,4 @70,r p @1s,9 @70,m j 9w @70,o k @1m,g @2i,e 5 0"⟩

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

def word326 : List PhaseDirect.Ticket := (tickets.drop 0).take 8
def word327 : List PhaseDirect.Ticket := (tickets.drop 8).take 1
def word328 : List PhaseDirect.Ticket := (tickets.drop 9).take 1
def word329 : List PhaseDirect.Ticket := (tickets.drop 10).take 1
def word330 : List PhaseDirect.Ticket := (tickets.drop 11).take 3
def word332 : List PhaseDirect.Ticket := (tickets.drop 14).take 3
def word334 : List PhaseDirect.Ticket := (tickets.drop 17).take 4
def word335 : List PhaseDirect.Ticket := (tickets.drop 21).take 2
def word336 : List PhaseDirect.Ticket := (tickets.drop 23).take 2
def word337 : List PhaseDirect.Ticket := (tickets.drop 25).take 11
def word338 : List PhaseDirect.Ticket := (tickets.drop 36).take 13
def word339 : List PhaseDirect.Ticket := (tickets.drop 49).take 6
def word341 : List PhaseDirect.Ticket := (tickets.drop 55).take 5
def word342 : List PhaseDirect.Ticket := (tickets.drop 60).take 1
def word343 : List PhaseDirect.Ticket := (tickets.drop 61).take 1
def word344 : List PhaseDirect.Ticket := (tickets.drop 62).take 2
def word345 : List PhaseDirect.Ticket := (tickets.drop 64).take 1
def word346 : List PhaseDirect.Ticket := (tickets.drop 65).take 4
def word347 : List PhaseDirect.Ticket := (tickets.drop 69).take 4
def word348 : List PhaseDirect.Ticket := (tickets.drop 73).take 1
def word349 : List PhaseDirect.Ticket := (tickets.drop 74).take 1
def word350 : List PhaseDirect.Ticket := (tickets.drop 75).take 1
def word351 : List PhaseDirect.Ticket := (tickets.drop 76).take 1
def word352 : List PhaseDirect.Ticket := (tickets.drop 77).take 6
def word353 : List PhaseDirect.Ticket := (tickets.drop 83).take 4
def word354 : List PhaseDirect.Ticket := (tickets.drop 87).take 7
def word355 : List PhaseDirect.Ticket := (tickets.drop 94).take 8
def word356 : List PhaseDirect.Ticket := (tickets.drop 102).take 5

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block008
