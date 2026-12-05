module

public import DiskCovering.N25.Lower.B15.PhaseExtra.Block023
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block024
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block025
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block026
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block028
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block029
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block023
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block024
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block025
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block026
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block028
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block029
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block014

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 125

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Block023.signatures,
  .extra PhaseExtra.Wide.Block028.signatures,
  .extra PhaseExtra.Block024.signatures,
  .extra PhaseExtra.Block025.signatures,
  .extra PhaseExtra.Wide.Block029.signatures,
  .extra PhaseExtra.Block026.signatures]

private def payload : CompactData.Payload := ⟨2615,
    "3h e2 5 0 1 2 0 2 9 2 3 9 3 4 9 4 5 9 0 0 l e2 7 0 1 9 0 6 7 0 6 9 0 7 8 1 @t,8 0 0 m e2 3 @b,6 6 7 @e,3 n @1o,4 9 @v,9 @1o,4 1 g e2 5 @e,8 6 4 6 \
      9 6 7 8 0 1 h e3 @28,5 8 9 1 2 3 1 3 9 5 @n,4 9 7 8 9 0 0 o @q,8 @1r,6 @q,5 8 6 @q,4 p e3 5 0 7 8 0 7 @2k,4 @1d,6 0 0 q e3 4 0 8 @h,4 @1r,8 r e3 \
      3 @h,3 @1f,7 1 i e3 3 @13,4 9 9 3 9 @e,3 j e4 2 5 6 7 5 @1k,4 s @b,4 @1v,5 1 k e5 3 @6n,9 0 0 t e5 @5d,6 @46,4 3 4 5 3 @71,4 u @k,7 @3d,6 @1t,6 \
      v e5 4 @k,9 @1z,4 2 0 @11,3 @1f,8 @2j,7 2 1 @11,3 @4y,5 @7z,7 2 2 @h,3 @62,5 @4v,7 2 3 e5 9 @7c,c @6s,8 @2s,4 @w,4 1 l e6 @4z,8 2 4 e7 @3q,4 \
      @2p,8 @k,6 5 e7 6 @2p,8 @3c,c 6 e7 @3c,a @ar,4 2 7 @14,3 @3c,4 @11,a @3i,5 8 @14,3 @a1,8 @h,5 9 e9 @1l,f a @h,3 @az,b 0 2 b e9 2 @7r,7 2 c e9 \
      @2d,6 @4z,f m ea 7 @9c,5 3 0 3 @61,4 @33,b d ea 5 1 2 3 @d4,b @k,3 e ea 4 @ey,b @h,3 f ea @hq,7 @3t,6 @bn,5 n @k,9 @d7,4 @2v,6 o ea @5,3 @2s,7 \
      @2e,5 @64,e 1 p @w,4 @1x,7 @br,5 4 2 @2w,c 1 q ea @ch,4 @29,b r @h,3 @1a,5 @ex,8 s eb @ex,7 @e,5 t ec @5,3 @5z,a @98,h g ec @az,9 @68,c h ec \
      @du,f i ec @79,6 @c0,c j ec 3 @4g,6 @e,5 k ec @mo,6 @y,c l @y,4 @g7,9 m ee 6 @84,c @11,8 n ee @ai,5 @mz,d @39,6 o @q,4 @7h,9 @oi,a 0 2 p @23,4 \
      @87,a @n,8 q @1d,3 3 @n,7 @5t,e r @q,3 @aa,7 @2t,f s @23,3 @7t,j t @1d,5 @ao,8 @bn,c u ef @9f,6 @9c,4 @ts,9 @ga,a 2 u ef 4 @n,9 7 @qp,4 v eg \
      @b6,5 @46,5 0 2 v eg @eu,5 @37,8 @1f,4 3 0 eg 4 @77,9 @h,5 1 eg 7 @fb,6 @hm,g 3 2 @q,4 @6b,k 3 3 @q,5 @xx,b @fp,8 3 4 @3l,4 @ou,8 3 5 eg 4 @bq,d \
      3 6 @2b,6 @r2,b @6j,7 4 0 eh @lx,6 @34,7 @uh,a 3 7 @q,j @26,6 8 @q,6 @cv,i 3 9 @q,4 @cv,k 3 a eh @l2,f @tt,e 3 b @1m,d @32,c c @q,b @ay,c 0 3 d \
      @q,3 @ek,l 3 e @q,3 @ek,l 3 f eh @l3,6 @bd,9 g eh @tp,k 3 h ei @19o,h 4 1 ej @7m,8 6 @ev,c 9 0 3 i @q,6 @3u,j j @q,6 @8c,j k ej @7m,i @1m,c l ej \
      @1b2,9 @6q,9 m @26,4 @3j,4 @1d,f 0 4 2 ej @1ac,7 @6t,9 0 4 3 @k,3 @7a,b @ds,5 4 ej @6n,c @1ao,8 4 5 ek @qv,4 0 9 @jz,5 4 6 el @yz,d @q,4 3 n \
      @k,9 @lw,5 @5f,5 o @k,4 @1a8,e 3 p el @1a8,e 3 q em 7 0 1 7 @1i4,6 1 @25,5 @4g,7 3 r em @nb,7 @3c,8 7 en @9t,o s @q,3 @p8,a @1im,7 @56,4 3 t en \
      @1j9,f @k,3 u @k,a @48,9 v @k,d @14,5 5 0 @34,4 @9b,f @1x,4 0 4 8 @q,j @a1,6 9 @3u,d @90,c a eo @rn,5 @1oi,9 5 1 eo @xv,7 @1o7,d 5 2 eo @1or,d \
      @3u,5 3 @17,5 @3r,h b @17,e @d2,5 c ep @16m,b 5 4 @e,4 @y,4 @e,5 5 eq 5 @y8,f 0 4 d eq @1c9,6 @h,9 e er @145,4 @i8,g 4 f @n,3 @jl,i 4 g er @2b,i \
      h es @1u,l i @n,3 @1u,j j es @1u,i k et @j3,7 @k,b l et 6 @13h,j 4 m et 3 @d7,a 4 n @e,4 @d1,8 4 o eu @1ta,8 5 6 eu @13,c p ew @p,9 7"⟩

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

def word506 : List PhaseDirect.Ticket := (tickets.drop 0).take 5
def word507 : List PhaseDirect.Ticket := (tickets.drop 5).take 6
def word508 : List PhaseDirect.Ticket := (tickets.drop 11).take 2
def word509 : List PhaseDirect.Ticket := (tickets.drop 13).take 8
def word510 : List PhaseDirect.Ticket := (tickets.drop 21).take 1
def word511 : List PhaseDirect.Ticket := (tickets.drop 22).take 5
def word513 : List PhaseDirect.Ticket := (tickets.drop 27).take 4
def word514 : List PhaseDirect.Ticket := (tickets.drop 31).take 9
def word515 : List PhaseDirect.Ticket := (tickets.drop 40).take 1
def word516 : List PhaseDirect.Ticket := (tickets.drop 41).take 7
def word518 : List PhaseDirect.Ticket := (tickets.drop 48).take 8
def word519 : List PhaseDirect.Ticket := (tickets.drop 56).take 2
def word520 : List PhaseDirect.Ticket := (tickets.drop 58).take 9
def word521 : List PhaseDirect.Ticket := (tickets.drop 67).take 11
def word522 : List PhaseDirect.Ticket := (tickets.drop 78).take 1
def word523 : List PhaseDirect.Ticket := (tickets.drop 79).take 9
def word524 : List PhaseDirect.Ticket := (tickets.drop 88).take 1
def word525 : List PhaseDirect.Ticket := (tickets.drop 89).take 4
def word526 : List PhaseDirect.Ticket := (tickets.drop 93).take 2
def word527 : List PhaseDirect.Ticket := (tickets.drop 95).take 8
def word528 : List PhaseDirect.Ticket := (tickets.drop 103).take 5
def word529 : List PhaseDirect.Ticket := (tickets.drop 108).take 2
def word530 : List PhaseDirect.Ticket := (tickets.drop 110).take 2
def word531 : List PhaseDirect.Ticket := (tickets.drop 112).take 3
def word532 : List PhaseDirect.Ticket := (tickets.drop 115).take 3
def word533 : List PhaseDirect.Ticket := (tickets.drop 118).take 4
def word534 : List PhaseDirect.Ticket := (tickets.drop 122).take 2
def word536 : List PhaseDirect.Ticket := (tickets.drop 124).take 1

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block014
