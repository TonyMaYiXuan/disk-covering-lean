module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block003
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block021
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block022
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block023
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block025
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block026
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block027
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block028
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block003
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block021
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block022
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block023
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block025
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block026
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block027
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block028
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block013

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 177

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Block021.signatures,
  .extra PhaseExtra.Wide.Block025.signatures,
  .extra PhaseExtra.Block022.signatures,
  .extra PhaseExtra.Wide.Block026.signatures,
  .main PhaseArea.Block003.shapes PhaseArea.Block003.publication.val PhaseArea.Block003.publication.property,
  .extra PhaseExtra.Wide.Block027.signatures,
  .extra PhaseExtra.Wide.Block028.signatures,
  .extra PhaseExtra.Block023.signatures]

private def payload : CompactData.Payload := ⟨4225,
    "4x da 7 0 1 2 0 2 9 0 6 9 2 3 9 3 4 9 4 5 6 4 6 9 0 0 b da 9 @q,7 7 8 0 7 @t,6 5 3 5 9 5 6 9 6 7 @w,3 c @1m,9 8 @t,3 4 2 4 @n,4 7 8 @q,3 d @q,d \
      @2c,4 @q,8 e da 6 @q,c 6 7 8 6 @n,4 f da 4 @n,6 4 @2n,5 0 0 g @14,4 @3d,7 1 2 @37,9 h @2h,4 @n,4 @k,3 @4t,8 @1d,6 i @4t,4 @2e,4 @q,5 @3x,4 @q,6 \
      @2q,8 j @1m,5 @1j,f @t,3 0 0 k @3g,4 @q,4 @6w,8 l @3x,8 @4h,5 9 0 1 d @y,5 @2k,6 @31,4 1 e db @8k,i @3r,6 m db @8k,8 @6y,8 @2e,6 @3r,8 n @1m,8 \
      @1j,b 7 5 @63,4 o db 5 @q,c @6n,5 p @1a,4 9 0 6 7 0 6 @6t,d 0 0 q @q,7 8 @q,3 @n,9 @5r,5 r @3m,4 @8q,a @3p,e 9 0 0 s @1m,6 @w,g @q,3 t @q,6 \
      @8z,7 @ei,c u db 4 @5s,b 9 0 1 f dc 5 @5d,h v dc @d7,7 @7m,d 1 g dd 3 @9r,5 3 1 3 9 0 2 0 dd 4 @ge,9 5 9 @v,3 h @h,3 @2j,5 7 8 @h,6 i de 5 @h,6 \
      @dw,6 @fq,4 2 1 de @2j,c @hw,4 7 @17,4 j @n,d @36,4 @n,5 k @n,4 @5h,9 @1a,9 l @n,d @1a,9 m df @4g,6 @n,4 0 2 2 dg @l0,i @6d,b 2 3 dg @ka,g @20,4 \
      @4k,4 4 @1m,4 @9k,j @jf,7 2 5 @1m,4 @q,f @2c,6 6 dg @99,6 @nw,6 @k,6 7 @k,d @1u,6 8 @4c,p @iv,6 n dh @m5,n 2 9 dh @kj,7 @fz,7 1 o di @23,6 3 0 3 \
      @26,7 @4t,e a @w,c 8 @3s,d @6l,5 b @w,7 @ik,a @35,e c di 7 @1m,8 @2f,a @1m,5 d @q,3 @un,g @6r,6 e di 5 1 2 3 @6r,e f @2w,a @kq,4 @qk,g 1 p di \
      @un,8 @2c,8 @7e,5 q @2t,3 @w0,g @ow,5 1 r @q,e @3g,6 @49,4 1 s @23,9 @wq,7 @n,6 t @1d,4 @rs,4 @lx,g 1 u @q,j @kz,6 v @23,4 @ej,g 0 3 0 @1d,6 \
      @n,b @6f,7 3 1 @6f,4 @oq,6 @mf,4 @f3,c @3p,4 3 2 @1m,6 @w,b @4f,7 3 3 @2z,6 @qc,a @8u,4 0 3 4 @1d,a @75,e 3 5 @1d,e @20,8 6 @n,3 @eg,d @b8,5 3 7 \
      @n,g @4w,6 8 dj 3 @b2,9 0 2 g dj @z8,t 3 9 @w,j @13v,b 3 a dj @104,c @er,b 3 b @q,d @49,c c dj @144,e 3 d @2t,4 @ov,q 3 e @w,6 @yl,d @3p,c f dj \
      5 @tx,f 0 3 g dj @tu,f @e1,5 3 h @46,4 @qy,k 3 i dk @6i,o @9y,5 4 m @w,4 @4l,q 4 n @1s,9 @nr,m h @1s,j @n7,c i dk @on,5 @r5,j j @q,6 @pd,j k \
      @38,a @o3,k 3 j @w,9 @vq,l 3 k @2i,3 @w,e @7i,8 l @7i,g @ud,e 3 @7i,5 @ew,r n @2i,9 @q4,f 3 o @q,4 @or,k 3 p @82,d @nh,c @4u,6 q @1m,6 @kr,j r \
      @1m,6 @ne,e @38,b s @1m,6 @w,8 @4o,b t @q,8 @6a,h u @q,a @r6,f v @b4,a @1g,e 5 0 dk @oj,9 @zu,b 5 1 dk @1gy,9 @hy,5 9 @k,3 2 dl @9t,t 2 l @w,9 \
      @1cd,l 5 3 @1s,g @4l,e 5 4 dl @o5,a @9q,4 5 5 @1d,4 @14w,4 1 2 9 1 @29,j 6 dl @n9,a @k,8 7 @1x,3 @1ar,8 @1x,5 8 dm @u5,c m dm @1me,k 5 9 dm \
      @mi,t 5 a @w,6 @r3,o 5 b @2f,4 @ea,g 0 5 c @n,3 @e4,a @1sk,8 5 d @n,3 @bp,7 @xl,b 5 e @n,g @7r,6 f dn @qu,u o dn @p2,o n @q,6 @p2,j o dn @1c9,g \
      @7y,4 5 g @2z,d @jz,h 5 h @3v,m @61,9 i @35,3 @kv,l 5 j @q,6 @18z,i 5 k dn @bk,b 5 l dn @1vz,7 @y,b m @4t,3 @k4,i 5 n dn @1xn,4 @19o,a 5 o do \
      @89,u p @w,4 @uz,q 5 @w,a @11r,l 5 q do @17j,n 5 r @1m,4 @ix,l @2i,6 s @1m,3 @12b,l 5 t do 6 @15m,j 5 u dp 3 @4l,9 0 2 p @e,3 @245,8 0 2 q dq \
      @3r,6 @1t9,4 @ds,e r @q,3 @63,d @bd,8 2 s @q,g @1g,9 t dq @ol,a @aq,5 v dq @92,5 @2dh,h @sp,7 6 0 dq @1ny,7 @2by,d 6 1 dq @1ch,c @158,5 6 2 dr 2 \
      @9d,7 2 u dr @2j8,5 @bg,8 0 2 v @h,6 @nm,5 @5z,4 7 0 ds 5 @4j,8 @2qk,7 0 7 1 ds @6x,4 @dc,7 7 2 ds 4 @m,4 9 9 2 9 9 4 9 9 0 6 3 dt @86,7 @19,5 3 \
      dt @2cb,5 @s,5 6 @v,4 4 du @h,5 @2ou,8 0 7 4 du @gt,4 @ol,d 7 5 du @4k,8 6 5 du @2aj,7 @5t,5 6 @e,8 @2l,4 6 7 dv @e4,i @3b,6 6 dv @1sj,f @5r,6 7 \
      dv 3 @5l,b 8 @e,4 @2nc,8 6 @e,3 @do,a 6 9 dw @do,b 6 a dx @e,c b dy @7p,9 @1lz,8 7 9 @k,3 @135,b @32,5 a dy @2ld,h 7 @1o,3 @4t,h c @k,a @f0,8 6 \
      c dz 7 @jh,l 0 7 d dz @1u,a 0 9 @2io,5 6 d e0 @jv,n 7 e @q,4 @1jo,k 7 f e0 @2o6,a @h0,4 7 g @17,3 @1x9,l 7 h @17,3 @q,8 @62,5 i @17,3 @26p,l 6 \
      @34,4 @1je,l 6 f e1 @90,b 7 j @e,3 @n2,9 7 k"⟩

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

def word478 : List PhaseDirect.Ticket := (tickets.drop 0).take 13
def word479 : List PhaseDirect.Ticket := (tickets.drop 13).take 10
def word480 : List PhaseDirect.Ticket := (tickets.drop 23).take 2
def word481 : List PhaseDirect.Ticket := (tickets.drop 25).take 3
def word482 : List PhaseDirect.Ticket := (tickets.drop 28).take 5
def word483 : List PhaseDirect.Ticket := (tickets.drop 33).take 1
def word484 : List PhaseDirect.Ticket := (tickets.drop 34).take 7
def word485 : List PhaseDirect.Ticket := (tickets.drop 41).take 2
def word486 : List PhaseDirect.Ticket := (tickets.drop 43).take 22
def word487 : List PhaseDirect.Ticket := (tickets.drop 65).take 11
def word488 : List PhaseDirect.Ticket := (tickets.drop 76).take 22
def word489 : List PhaseDirect.Ticket := (tickets.drop 98).take 7
def word490 : List PhaseDirect.Ticket := (tickets.drop 105).take 8
def word491 : List PhaseDirect.Ticket := (tickets.drop 113).take 12
def word492 : List PhaseDirect.Ticket := (tickets.drop 125).take 7
def word493 : List PhaseDirect.Ticket := (tickets.drop 132).take 2
def word494 : List PhaseDirect.Ticket := (tickets.drop 134).take 7
def word495 : List PhaseDirect.Ticket := (tickets.drop 141).take 3
def word496 : List PhaseDirect.Ticket := (tickets.drop 144).take 3
def word497 : List PhaseDirect.Ticket := (tickets.drop 147).take 2
def word498 : List PhaseDirect.Ticket := (tickets.drop 149).take 5
def word499 : List PhaseDirect.Ticket := (tickets.drop 154).take 5
def word500 : List PhaseDirect.Ticket := (tickets.drop 159).take 1
def word501 : List PhaseDirect.Ticket := (tickets.drop 160).take 1
def word502 : List PhaseDirect.Ticket := (tickets.drop 161).take 5
def word503 : List PhaseDirect.Ticket := (tickets.drop 166).take 2
def word504 : List PhaseDirect.Ticket := (tickets.drop 168).take 7
def word505 : List PhaseDirect.Ticket := (tickets.drop 175).take 2

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block013
