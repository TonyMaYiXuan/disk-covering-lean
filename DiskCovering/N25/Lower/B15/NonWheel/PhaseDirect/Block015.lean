module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block003
public import DiskCovering.N25.Lower.B15.PhaseArea.Block004
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block026
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block027
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block028
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block029
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block030
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block029
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block030
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block031
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block032
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block003
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block004
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block026
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block027
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block028
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block029
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block030
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block029
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block030
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block031
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block032
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block015

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 217

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Block026.signatures,
  .extra PhaseExtra.Wide.Block029.signatures,
  .extra PhaseExtra.Wide.Block030.signatures,
  .main PhaseArea.Block003.shapes PhaseArea.Block003.publication.val PhaseArea.Block003.publication.property,
  .main PhaseArea.Block004.shapes PhaseArea.Block004.publication.val PhaseArea.Block004.publication.property,
  .extra PhaseExtra.Block027.signatures,
  .extra PhaseExtra.Block028.signatures,
  .extra PhaseExtra.Wide.Block031.signatures,
  .extra PhaseExtra.Block029.signatures,
  .extra PhaseExtra.Wide.Block032.signatures,
  .extra PhaseExtra.Block030.signatures]

private def payload : CompactData.Payload := ⟨4935,
    "61 ex 4 3 4 9 4 5 9 5 6 9 6 7 9 0 0 8 ex 2 @b,7 1 q ey @5,3 2 0 2 9 0 8 9 2 3 4 2 @14,b 7 8 9 0 0 9 @w,4 9 0 7 8 0 7 9 1 2 3 1 3 9 3 4 5 3 @23,a \
      a ey 7 @w,4 8 @t,7 @1m,b b @q,3 @1j,5 @2f,8 6 4 @1g,7 c ey 5 @q,6 @43,b d @1a,3 @3m,a @17,7 @20,5 e ey 2 2 3 @11,6 f @31,4 2 0 2 3 0 3 @37,4 \
      @31,a 1 r @4n,6 @3r,4 @5j,k 1 s @37,3 @4k,5 @h,6 3 9 @k,3 t ez 3 2 @5r,4 @17,4 0 0 g ez 0 0 1 u f1 0 0 0 h f2 @5v,5 6 7 0 6 @6x,4 @2a,5 @13,4 0 \
      0 i f2 5 @5p,h j @k,4 @1y,6 @k,9 k f2 2 0 7 8 5 6 9 0 1 v f2 4 0 8 @v,4 @3u,7 2 0 @h,5 @4b,a 2 1 f3 7 @30,9 @40,9 @1o,4 0 l f3 4 @88,6 @85,8 m \
      @h,3 @1o,c 0 n f5 @ce,c @1o,a @w,7 3 q f5 @dl,8 0 o f6 @17,t 4 0 f6 @9o,5 @4s,5 @eb,e p f6 @3r,e 2 2 f6 6 @14,5 @eg,a @5l,5 3 f6 @9w,4 @1o,d 2 4 \
      f7 @c2,6 @g2,7 2 @f6,4 7 5 @40,4 q @q,e @8u,b r @q,4 @hf,d @5g,8 s @q,d @1g,c t f7 5 @q,9 @2q,8 u @k,6 @ij,8 @5o,5 v @1u,3 @id,d @2k,8 5 0 @1a,3 \
      @4k,a @k,6 1 @k,3 @id,8 @5u,7 5 2 @k,7 @2v,7 @k,5 3 f7 @bc,4 @iu,6 @h,5 4 f7 @ir,4 @8g,8 5 f8 @h5,b 5 5 f8 0 0 2 6 f9 @9g,7 @m,8 @h,4 @ak,8 \
      @1v,5 7 f9 @h8,9 @40,9 8 @k,4 @ah,9 @6e,5 5 9 f9 4 @pe,d 5 a fa @md,a @s7,d 5 b fa 6 @ab,6 @h3,d 5 c @1d,4 @kq,d @q,8 d fa 4 @1r,a 9 9 0 2 7 fb \
      @c5,8 6 @17,f e @q,9 @cv,f 5 f @q,9 @f1,4 @re,b 5 g @q,8 @i8,f 0 5 h fb @4q,5 @th,f 5 i @1d,6 @ho,i 5 j @q,4 @6q,4 1 2 3 @23,e k @q,4 @4w,4 \
      @66,b @3p,4 0 5 l @q,6 @ge,i 5 m @3j,4 @q,a @23,8 n @1d,8 @89,h o @q,6 @vz,5 @6c,e p @q,8 @4z,h q @q,5 @11w,8 @4z,c r @q,7 @7s,f 8 0 5 s @49,3 \
      @fr,7 @dv,c t fb @pu,9 @et,6 u fb @jd,a @4k,8 v @11,3 @u5,4 @ja,8 6 0 fb 3 @h,3 6 7 8 6 @e,4 1 @b1,7 @fr,h 2 8 fb @124,9 @4s,9 @6b,b 2 9 fb \
      @hu,e 2 a fc @vf,6 @147,7 @6y,g 6 2 @w,7 @12c,a @9a,d 6 3 @w,9 @pd,8 @kz,d 6 4 @w,4 @141,j @1s,8 5 fc @q,3 8 @ir,f @8w,4 6 6 @4a,c @ow,b @56,8 b \
      @56,g @y7,f c @2i,3 @11h,k 0 2 d @q,4 @1j,7 1 2 3 @1g,b e @4u,6 @1fm,o 2 f @w,6 @9r,a @11z,f g fc @xz,4 @6d,8 @t,4 0 2 h @k,3 @29,8 @ua,7 2 i \
      @3m,3 @yj,l 2 j @q,a @6o,f k @20,3 @fc,f 2 l @1a,3 @66,7 @ad,a @3u,5 m fc @vz,c @1u,6 n @k,7 @1r,6 @bk,5 2 o fd @gb,n 6 7 fd @w2,9 @37,b 6 8 fd \
      5 @sp,f 0 6 9 fd @1jm,o @j4,6 a @1g,4 @md,d 0 6 b fd 3 @7l,a 6 c @1u,6 @qu,8 @7r,h p ff @3a,7 @z,6 @4h,5 d ff @1sf,i @ks,b 6 e @1g,4 @ct,d 0 6 f \
      @k,d @20,6 g ff 7 @l9,n h @1a,3 @yg,f 6 i ff @18g,e 6 j @11,3 @1fv,f 6 k ff @wl,5 @p3,b @b9,5 q @4y,4 @88,f @pq,c r ff @bl,i s ff @qa,7 0 9 9 7 \
      @15k,4 t fg @qa,u l fg @14a,9 @91,e 6 m fg @1c9,e 6 n @h,3 @1c9,c 6 o fg 5 @b9,5 @fq,b 6 p fg @1c9,h 6 q @k,d @14,6 r @3c,4 @cd,l u fh @d9,f \
      @h6,e 4 1 fi 3 @1iw,9 0 6 s fj 3 @le,7 @6m,4 v @e,3 8 @4d,4 @e,4 7 0 fk @1pf,n 6 t @q,e @17l,a 6 u fk @js,7 @1sp,d 6 v @1d,4 @45,d @23,7 8 @2t,5 \
      @19o,k 8 1 fk @1q2,c @k,6 2 @k,3 @25e,f 8 3 @37,3 @xe,i 8 4 @17,3 @1pf,f 8 5 @k,7 @qk,b 8 6 fk @gz,e 8 7 @5f,4 @gf,a @n,7 7 1 fl 4 @62,c 0 8 8 \
      fl @lu,t 8 9 @w,d @tx,h 8 a fl @8b,8 @w,7 @n,6 b @n,b @6e,b c fl @8y,o d @q,e @8y,b e @23,4 @1im,h 8 f @1d,6 @m1,7 @43,c g fl @1zt,9 @3d,9 h fm \
      3 @40,6 @1o,5 i fm @v1,9 @g4,8 8 j fm @2v,4 @1mu,g 8 k @1l,3 @1fq,9 7 2 fn @292,u @w,8 @1a9,n 8 l fn @o9,f @6e,9 m fn 5 @1v9,g 8 n @1a,8 @32,9 \
      @3s,8 3 @20,a @2ho,e 7 4 @q,6 @1ct,i 7 5 @2q,3 @19l,f 7 6 fn @6t,k 7 7 @n,3 @1oo,i 7 8 @n,a @5x,b 7 9 @37,3 @h4,5 @37,h a @q,5 @15r,j 7 b @23,3 \
      @w9,i 7 c @n,7 @hx,e 7 d fn @2op,h 7 e @k,a @3u,9 f @k,4 @vs,e 7 g @k,7 @10h,b 7 h @k,d @1mk,5 7 i fo @d7,u 3 @w,7 @d7,o o fo @27w,n 8 p @q,4 \
      @23n,f @q,6 q @1g,9 @dd,g j fo @1f7,9 @iq,5 @y2,4 k @1a,6 @aq,j l @q,6 @dx,j m @3g,6 @11k,e @1g,5 n fo @e3,9 @1ik,b 7 o @n,a @eq,c p fo 3 @n,3 \
      @fr,8 @54,4 @1pc,e @3u,8 r @q,3 @ek,m s @2h,3 @d7,j t fo @d7,i u @k,4 @k8,f v @k,a @cn,8 9 0 @k,d @cn,5 9 1 fo @1do,e 9 2 fp @1c2,4 @1mu,a 8 r \
      fp @38x,4 @e,3 0 9 3 fq @c4,o s fq @em,o @bk,5 8 t fq @bk,e @ea,4 u @k,a @8a,8 8 v @2q,8 @59,g a 0 @q,4 @eu,k a 1 @3g,4 @21e,q a 2 @w,d @uj,h a \
      3 @w,g @lu,e a 4 fq @11t,k a 5 @41,6 @1nu,b @bo,7 a 6 @1d,6 @q,7 @64,8 a 7 @2w,6 @n,a @84,e a 8 @29,3 @1o0,l a 9 fq @1io,7 @au,4 a a fq @3es,e a \
      b @2h,a @2m6,c @15t,8 9 @5d,6 @is,g 9 5 fq 6 @fr,e 8 @2xh,4 9 6 fq @2io,e 9 7 ft 1 @6p,5 c ft @33s,4 @gd,8 8"⟩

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

def word537 : List PhaseDirect.Ticket := (tickets.drop 0).take 2
def word538 : List PhaseDirect.Ticket := (tickets.drop 2).take 10
def word539 : List PhaseDirect.Ticket := (tickets.drop 12).take 2
def word541 : List PhaseDirect.Ticket := (tickets.drop 14).take 1
def word542 : List PhaseDirect.Ticket := (tickets.drop 15).take 6
def word543 : List PhaseDirect.Ticket := (tickets.drop 21).take 3
def word545 : List PhaseDirect.Ticket := (tickets.drop 24).take 2
def word546 : List PhaseDirect.Ticket := (tickets.drop 26).take 5
def word547 : List PhaseDirect.Ticket := (tickets.drop 31).take 12
def word548 : List PhaseDirect.Ticket := (tickets.drop 43).take 2
def word549 : List PhaseDirect.Ticket := (tickets.drop 45).take 5
def word550 : List PhaseDirect.Ticket := (tickets.drop 50).take 4
def word551 : List PhaseDirect.Ticket := (tickets.drop 54).take 23
def word552 : List PhaseDirect.Ticket := (tickets.drop 77).take 19
def word553 : List PhaseDirect.Ticket := (tickets.drop 96).take 7
def word555 : List PhaseDirect.Ticket := (tickets.drop 103).take 12
def word556 : List PhaseDirect.Ticket := (tickets.drop 115).take 8
def word557 : List PhaseDirect.Ticket := (tickets.drop 123).take 1
def word558 : List PhaseDirect.Ticket := (tickets.drop 124).take 1
def word559 : List PhaseDirect.Ticket := (tickets.drop 125).take 2
def word560 : List PhaseDirect.Ticket := (tickets.drop 127).take 12
def word561 : List PhaseDirect.Ticket := (tickets.drop 139).take 10
def word562 : List PhaseDirect.Ticket := (tickets.drop 149).take 4
def word563 : List PhaseDirect.Ticket := (tickets.drop 153).take 20
def word564 : List PhaseDirect.Ticket := (tickets.drop 173).take 20
def word565 : List PhaseDirect.Ticket := (tickets.drop 193).take 2
def word566 : List PhaseDirect.Ticket := (tickets.drop 195).take 20
def word569 : List PhaseDirect.Ticket := (tickets.drop 215).take 2

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block015
