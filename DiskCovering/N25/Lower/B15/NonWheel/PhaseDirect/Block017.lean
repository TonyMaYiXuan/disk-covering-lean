module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block004
public import DiskCovering.N25.Lower.B15.PhaseArea.Block005
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block031
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block032
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block033
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block034
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block035
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block036
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block037
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block038
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block004
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block005
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block031
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block032
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block033
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block034
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block035
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block036
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block037
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block038
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block017

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 207

private def banks : Array Codec.SourceBank := #[
  .main PhaseArea.Block004.shapes PhaseArea.Block004.publication.val PhaseArea.Block004.publication.property,
  .extra PhaseExtra.Block031.signatures,
  .extra PhaseExtra.Wide.Block034.signatures,
  .extra PhaseExtra.Wide.Block035.signatures,
  .extra PhaseExtra.Block032.signatures,
  .extra PhaseExtra.Wide.Block036.signatures,
  .main PhaseArea.Block005.shapes PhaseArea.Block005.publication.val PhaseArea.Block005.publication.property,
  .extra PhaseExtra.Wide.Block037.signatures,
  .extra PhaseExtra.Block033.signatures,
  .extra PhaseExtra.Wide.Block038.signatures]

private def payload : CompactData.Payload := ⟨5312,
    "5r gu 9 0 1 2 0 2 9 0 8 9 2 3 9 3 4 9 4 5 6 4 6 9 6 7 9 7 8 9 0 0 c @w,j 9 5 6 7 5 @w,7 d @w,4 @t,4 1 2 3 1 @w,j e @w,4 8 1 2 9 1 @1s,7 5 3 @w,c \
      1 n @1s,6 7 8 0 7 @1v,j 0 1 o @1s,d 4 2 @4g,f 2 c gu 5 @w,4 8 9 5 @k,a d gu 7 @29,6 @5t,f 0 2 e @q,g @2w,8 2 f gu 6 @q,6 @n,8 @1d,6 g gu 4 @6x,5 \
      @3d,4 @2k,5 h @h,5 @5j,6 @h,5 i gv @3l,h 1 p gv 4 1 2 @3c,b 1 q gv 7 @92,b @25,4 @4s,8 j gv @8w,9 @68,9 @5o,c k @2n,3 @4y,b @45,5 l gv @45,6 \
      @11,9 m @34,4 @8s,7 @y,5 n gv 4 @s,6 1 9 9 3 9 @h,3 o gw 6 @9q,e @14,6 p gw 5 @7e,b @k,6 q gx @c2,l @eq,9 f @w,4 @c2,9 @51,g 0 0 g @w,g @1v,d 0 \
      0 h gx 7 @8h,6 @2i,g 1 r gx 5 @1m,9 @1a,7 1 s gx 6 @8q,7 @n,c 2 r @1x,4 @9d,7 @8h,e @1d,5 @2n,4 @n,e t @n,4 @1a,i u @n,3 @3u,i 2 v gy 4 @7p,d 3 \
      0 gz @iv,o @4n,6 t gz 4 @w,3 @h9,9 0 1 u gz 7 @do,9 @lu,d 1 v gz @az,f @ht,5 4 0 gz 7 @2h,h 8 6 8 @q,3 1 @2k,3 @eb,b 0 3 1 @17,j @2k,5 3 2 gz 6 \
      @g5,j 3 3 gz 4 @fz,8 @2b,5 3 4 gz 4 @nb,d 3 5 h0 @sn,u i @w,4 @et,c @w,f j h0 @oj,n 3 6 h0 @nt,k 3 7 h0 @4q,9 @3s,c 8 @n,a @5d,c 9 h1 @w6,u k \
      @w,4 @ic,r l @w,6 @x2,p m h1 7 @1s,l 0 4 2 @q,5 @c1,k 3 @q,4 @ii,a @64,b a @32,4 8 @1g,6 @ko,5 @32,e 3 b @32,b @7q,e c @q,3 @fq,l 3 d h1 @dw,o e \
      h1 @8j,l f h1 @rf,c @4z,5 3 g h2 @87,u n @w,4 @9z,i @2c,8 4 4 h2 @di,9 @1m,e 4 5 h2 5 @1m,6 @5p,b h @26,4 @fo,f @4i,c i @3y,g @7h,f j h2 @xg,k 3 \
      k h2 7 @10s,m 3 l h3 @px,t 4 6 h3 @16m,i @2c,6 m h3 @9q,o n h5 5 @k,h o h7 @2w,u 7 h7 @2w,o p h7 @2w,o q h7 @2w,c @py,6 r h8 @d6,l s h8 @43,i t \
      h9 @17,l u h9 @17,i v ha @dh,8 @cr,m 8 ha @cr,h 5 0 hc @n4,f @10w,e 4 9 hc @14q,5 @1dx,c 5 1 hd 3 @e,b 2 he @v5,u o @w,4 @ij,r p @1s,9 @vb,l 4 a \
      he @qq,j @q,5 b he 3 @1m,6 @5m,5 3 he @17j,9 @3j,b 5 4 he @1ja,h 5 5 @43,g @ct,e 5 6 @37,6 @1iz,b @1m,8 7 @26,4 @ez,a @1a,5 8 @1a,5 @20,b @57,8 \
      5 9 @1a,5 @1et,d 5 a hf @8f,u q @w,4 @8f,q 6 0 hf @cl,9 @83,9 c hf @83,o d hf 4 @1a,6 @3j,8 b hf @86,l c @2e,4 @86,f d @2e,6 @7a,j e @1a,4 @7a,f \
      f @k,7 @1qn,b 5 g @k,5 @74,e h hg @68,u 1 hg @1mt,5 @12b,8 @40,b i hg 3 0 1 @20,9 j hg 5 @1o,g 5 k hg 3 2 3 @e,9 l hh @a2,t 6 2 hh @96,7 @w,3 \
      @2s,8 m hh @qv,9 @ll,e 5 n @q,a @8s,f o hh 3 1 @hw,5 @e,5 p hh @pl,h 5 q hi @o5,u e hi @o5,i r hj @1q8,k 4 f hj @1mb,7 @6e,8 s hj 4 @v,9 @1zl,4 \
      5 t hk @6v,u 3 @w,j @1ao,b 6 4 @w,4 @1ye,q 6 5 @w,6 @1gy,o 6 6 @1s,d @6o,g 0 4 g @1s,g @2ew,e 4 h hk @1sl,a @1d,5 i hk @1uf,l j @n,4 @2gq,g 0 4 \
      k @67,d @1oo,h 5 u @73,m @w,9 v hk @21y,k 7 0 @5y,j @hn,b 7 1 @7q,m @1s,9 2 hk @1kw,f @q,9 3 hk 5 @2fn,c @k,5 4 hk 3 @2h5,a 7 5 hk 6 @cm,f 1 9 \
      @n,3 6 hk 4 @7j,9 2 @h,4 7 hl @e2,u @w,k @ca,c 8 @w,4 @e2,r 9 @w,6 @e2,p a @2o,9 @156,a @e2,c l @3k,g @e2,f m @w,4 @1um,q 4 n @w,7 @2uq,n 4 o \
      @5c,d @hm,i p hl @10n,f @w,7 0 4 q @62,g @2i,f r @1m,5 @hy,k s hl @2iu,d @2bt,7 7 8 @n,9 @2uc,c 7 9 hl @vn,7 @x3,a 7 @8m,5 @2yw,q 7 b @6u,m @w,9 \
      c @5y,j @25e,5 7 d @q,6 @14x,7 @2xn,b 7 e @q,b @32,e f hl 3 @6f,6 @4c,5 g hl @ik,4 @ja,9 @y,5 h hl @oo,9 @1ac,b 7 i hl @1x9,6 @c7,h 7 j hm \
      @28f,d @6z,a 4 t hm @7j,c @9d,6 u @k,4 @1ai,6 @an,9 v hm @ih,t 8 0 @1g,4 @bj,7 @20,7 8 1 @k,d @14,6 2 @k,7 @34,b 8 3 hm 5 @9f,g 8 4 @34,4 @tg,q \
      7 k @w,4 @ix,i @w,7 a 0 2 0 0 2 1 0 4 0 0 4 1 0 6 0 0 6 @6,3 2 2 d 1 8 0 0 8 2 7 l @1p,1f 0 8 0 2 e 1 8 1 7 m @1p,t 7 @1p,d @33,4 @6,3 2 7 n hm \
      @c2,c @hl,9 o hn @tr,u b @w,j @rz,c c @w,4 @ih,q 6 d @w,4 @1ka,r e @w,g @vj,f f @w,6 @vj,p g @4g,9 @25r,l 8 5 hn @1rw,7 @18p,7 8 6 @35,d @tc,h 8 \
      7 hn @1tz,n 8 8 hn @1ob,6 @fn,6 9 hn 6 @vz,j 8 a hn @1kq,9 @k,9 @90,a @3od,l 7 p hn @tk,l q @9n,g @ht,f r @4q,b @d1,e s hn @1q9,n 7 t @q,a @s4,f \
      u @q,d @1g,c v hn @1gk,f @2t,5 9 0 hn @3ra,e 9 1 @7m,4 @1cr,h 9 2 ho @2qw,k 9 3 ho @3oc,h 9 4 ho @3h4,9 @7u,5 9 5"⟩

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

def word606 : List PhaseDirect.Ticket := (tickets.drop 0).take 12
def word607 : List PhaseDirect.Ticket := (tickets.drop 12).take 8
def word608 : List PhaseDirect.Ticket := (tickets.drop 20).take 2
def word609 : List PhaseDirect.Ticket := (tickets.drop 22).take 10
def word610 : List PhaseDirect.Ticket := (tickets.drop 32).take 1
def word611 : List PhaseDirect.Ticket := (tickets.drop 33).take 10
def word612 : List PhaseDirect.Ticket := (tickets.drop 43).take 6
def word613 : List PhaseDirect.Ticket := (tickets.drop 49).take 12
def word614 : List PhaseDirect.Ticket := (tickets.drop 61).take 8
def word615 : List PhaseDirect.Ticket := (tickets.drop 69).take 3
def word617 : List PhaseDirect.Ticket := (tickets.drop 72).take 1
def word619 : List PhaseDirect.Ticket := (tickets.drop 73).take 4
def word620 : List PhaseDirect.Ticket := (tickets.drop 77).take 2
def word621 : List PhaseDirect.Ticket := (tickets.drop 79).take 2
def word622 : List PhaseDirect.Ticket := (tickets.drop 81).take 2
def word624 : List PhaseDirect.Ticket := (tickets.drop 83).take 2
def word625 : List PhaseDirect.Ticket := (tickets.drop 85).take 1
def word626 : List PhaseDirect.Ticket := (tickets.drop 86).take 12
def word627 : List PhaseDirect.Ticket := (tickets.drop 98).take 11
def word628 : List PhaseDirect.Ticket := (tickets.drop 109).take 5
def word629 : List PhaseDirect.Ticket := (tickets.drop 114).take 6
def word630 : List PhaseDirect.Ticket := (tickets.drop 120).take 2
def word631 : List PhaseDirect.Ticket := (tickets.drop 122).take 3
def word632 : List PhaseDirect.Ticket := (tickets.drop 125).take 19
def word633 : List PhaseDirect.Ticket := (tickets.drop 144).take 24
def word634 : List PhaseDirect.Ticket := (tickets.drop 168).take 13
def word635 : List PhaseDirect.Ticket := (tickets.drop 181).take 23
def word636 : List PhaseDirect.Ticket := (tickets.drop 204).take 3

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block017
