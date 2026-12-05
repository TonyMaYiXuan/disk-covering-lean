module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block000
public import DiskCovering.N25.Lower.B15.PhaseArea.Block001
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block008
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block009
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block010
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block007
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block008
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block009
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block010
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block000
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block001
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block008
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block009
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block010
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block007
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block008
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block009
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block010
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block007

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 173

private def banks : Array Codec.SourceBank := #[
  .main PhaseArea.Block000.shapes PhaseArea.Block000.publication.val PhaseArea.Block000.publication.property,
  .extra PhaseExtra.Block008.signatures,
  .extra PhaseExtra.Wide.Block007.signatures,
  .main PhaseArea.Block001.shapes PhaseArea.Block001.publication.val PhaseArea.Block001.publication.property,
  .extra PhaseExtra.Wide.Block008.signatures,
  .extra PhaseExtra.Block009.signatures,
  .extra PhaseExtra.Wide.Block009.signatures,
  .extra PhaseExtra.Block010.signatures,
  .extra PhaseExtra.Wide.Block010.signatures]

private def payload : CompactData.Payload := ⟨4469,
    "4t 83 9 0 1 2 0 2 9 0 8 9 2 3 9 3 4 9 4 5 9 5 6 9 6 7 9 7 8 9 0 0 p 83 4 @n,c 0 1 e 84 2 @h,6 0 1 f 85 5 0 7 8 @v,e g 85 @28,t 2 c 86 3 @n,5 5 3 \
      5 9 0 1 h 86 @1a,8 7 8 0 7 9 2 3 4 2 @1d,b 0 2 d 86 5 0 1 @t,7 @k,8 e 86 7 @k,4 8 9 1 2 3 1 3 @2k,c f 86 6 @17,6 @3a,c 0 2 g @1d,3 @3x,4 @2k,d \
      @1d,5 h 86 2 5 6 7 5 @11,4 i 89 9 @2y,9 1 2 @57,g 0 0 q 8b @4q,l 6 4 @w,6 1 i @w,g @6c,7 @2o,7 1 j @w,4 @2o,f @w,c k 8b 4 @h,8 @29,6 l 8b 7 \
      @29,6 @7p,h j 8b 5 @q,8 @1r,8 2 k @k,8 @43,a 2 @1u,5 @37,9 @8c,4 @5v,6 0 2 m @q,d @2q,7 @1g,5 n 8b 6 @7b,i 0 2 o @1d,6 @ac,4 @1a,a @8z,5 p @60,6 \
      @q,7 @5x,d @w,5 q @29,3 @b8,j r 8c @fb,t 3 0 @w,4 @b3,q 3 1 @1s,7 3 0 3 @12,7 @w,d 1 m @2o,9 @bz,m n 8c 7 @1m,4 8 @4x,9 @3e,8 1 o 8c @9q,9 @7q,9 \
      s @1a,3 @aa,8 @bq,d 2 t @1a,a @3m,4 @k,5 u @1a,4 @ag,d @1a,8 v @5y,g @d6,e 4 @6u,k @32,b 4 1 @2i,d @5s,b 4 2 @q,6 @lx,i 4 3 @2c,6 @cb,b @a2,d 4 \
      4 8c @du,5 8 @26,a @n,5 5 @61,3 @ad,f 4 6 8d 4 @s0,c 0 1 p 8d 2 @b,7 4 7 8e @cx,u 2 @w,4 @cx,r 3 @w,6 @5d,8 @1s,h 4 8e @ar,6 @dt,4 @46,e 8 8e 5 \
      1 2 3 @k,e 9 8e 5 @2q,g 4 a 8f @4i,u 5 8f @er,o q @q,3 @p7,l 4 b @q,a @bv,f c @q,4 @ed,k 4 d @3s,4 @dh,r e @1m,d @32,c f @q,6 @dh,j g @2c,6 \
      @dh,p h @w,d @6a,h 4 i @70,a @1m,f j 8f @qo,k 4 k 8g @l4,d @em,5 r 8h @7h,c @pa,c s 8l @5v,7 @e2,f 0 1 t 8l @cd,i l 8m @bt,8 6 7 0 6 @1j,4 @1g,e \
      u @w,9 @rg,m v 8m @32,5 6 @h4,c @t,4 0 5 0 8m 6 @145,h 9 0 4 m @29,4 @32,a @4l,g 4 n @29,6 @jg,e @4r,5 o @1m,6 @ja,g @zi,8 4 p 8m @1eq,4 @4l,9 \
      @1g,5 q 8m @na,4 @9e,9 0 4 r @11,3 @1b4,8 @af,8 s @37,3 @iv,a @63,6 8 6 @q,4 t @1r,3 @bs,5 @17,8 u 8m 4 @8w,b 8 0 4 v 8n @kp,u 6 @w,7 @118,n 5 1 \
      @1s,9 @ao,l 5 2 @w,9 @ao,l 5 3 @w,4 @9b,l @au,6 4 @w,p @2o,6 5 8n @81,a @29,4 6 0 8n 4 @8w,a 9 @h,3 1 8o @1u,u 6 8o @7n,c 9 0 6 2 8p @vy,u 7 \
      @w,4 @6r,r @w,a @ft,b @dn,9 0 6 3 8p @l7,7 @w,6 @3e,b 4 8p @mh,7 @12a,5 @ap,5 6 5 @3y,6 @5b,o 6 6 @26,4 @1ix,k 6 @3s,5 @18h,q 6 8 @6g,p @4o,6 9 \
      @w,6 @12e,o 6 a @w,a @ug,k 6 b @4a,6 @tk,a @kq,8 6 c @q,3 @gf,l 6 d @q,6 @v0,i 6 e 8q @9i,o @ba,6 8 @w,9 @jt,m 9 @w,4 @d2,r a @w,6 @190,p b \
      @2o,7 @ll,o @3k,a @eu,m @3k,5 @1s,8 @68,j f 8q 7 0 1 @t,4 @yr,g 6 g @4a,6 @ea,p h @62,d @59,g 0 6 i 8q 5 @e4,h j 8r @4u,u a 8r @is,n 5 b @q,4 \
      @19u,f @fk,5 5 c 8r @1zj,a @1d,b d @2z,4 @9l,q 5 e @1j,3 @9c,d @26,6 f 8r @yx,a @lo,7 5 g @17,3 @gf,i 5 h @5p,9 @e3,l 6 k @w,4 7 @8r,6 1 @pd,j l \
      @5v,4 @w,5 @i7,g m @58,6 @aj,p n 8s @93,u i @w,4 @1s,r o 8s @3b,4 @2j1,j 6 p @q,3 @2h4,l 6 q 8t 4 0 1 @99,a 0 5 j 8t 3 0 6 @1b4,8 5 k 8t @1br,7 \
      @2y,e r @n,4 @l5,g 0 6 s 8t @2pe,9 @12o,5 6 t 8u @w3,8 7 8 @5i,8 l 8u @2b,k 5 m 8u @3t,4 @14,b n @h,5 @199,a 5 o @25,3 @4a,8 @15d,8 p @25,3 \
      @dr,a @16w,9 q 8u 3 @21j,9 0 5 r @1l,3 @zn,5 @6w,b u 8v @qp,u c @w,4 @o1,q 5 s @w,7 @bw,o t @w,4 @1p,7 @p0,f @1s,5 u 8v @1r1,k 5 v 8v @6t,4 \
      @9f,b v 8w @4o,u d @w,6 @vd,p e 8w @2w,k 7 0 8w @pe,8 @9e,a @35,5 8 @q,a @lb,e 0 8 1 @23,3 @230,h 0 8 2 @1d,4 @1ro,f @q,6 3 @58,g @ie,e 8 4 \
      @58,p @1o0,5 8 5 @2i,3 @am,l 8 6 8x @331,4 @1b5,d 7 1 @k,3 @159,e 0 7 2 8x @bq,t 8 7 @w,9 @rw,l 8 8 @w,4 @rw,6 @2z,4 @r6,g 8 9 8x @2ct,c @sg,5 8 \
      a 8y @15n,t 7 3 8y 4 @300,8 @3p,6 b 8y @nh,6 @78,d 0 8 c 8y @2kn,h 8 d 8z @37a,8 8 e 8z 4 @m,7 9 9 3 9 @h,3 f 90 @74,c @3c5,5 7 4 90 @pd,4 @y,3 \
      5 9 9 7 @11,4 g"⟩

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

def word291 : List PhaseDirect.Ticket := (tickets.drop 0).take 2
def word292 : List PhaseDirect.Ticket := (tickets.drop 2).take 1
def word293 : List PhaseDirect.Ticket := (tickets.drop 3).take 2
def word294 : List PhaseDirect.Ticket := (tickets.drop 5).take 7
def word297 : List PhaseDirect.Ticket := (tickets.drop 12).take 1
def word299 : List PhaseDirect.Ticket := (tickets.drop 13).take 13
def word300 : List PhaseDirect.Ticket := (tickets.drop 26).take 16
def word301 : List PhaseDirect.Ticket := (tickets.drop 42).take 2
def word302 : List PhaseDirect.Ticket := (tickets.drop 44).take 6
def word303 : List PhaseDirect.Ticket := (tickets.drop 50).take 12
def word304 : List PhaseDirect.Ticket := (tickets.drop 62).take 1
def word305 : List PhaseDirect.Ticket := (tickets.drop 63).take 1
def word309 : List PhaseDirect.Ticket := (tickets.drop 64).take 2
def word310 : List PhaseDirect.Ticket := (tickets.drop 66).take 13
def word311 : List PhaseDirect.Ticket := (tickets.drop 79).take 8
def word312 : List PhaseDirect.Ticket := (tickets.drop 87).take 2
def word313 : List PhaseDirect.Ticket := (tickets.drop 89).take 14
def word314 : List PhaseDirect.Ticket := (tickets.drop 103).take 11
def word315 : List PhaseDirect.Ticket := (tickets.drop 114).take 12
def word316 : List PhaseDirect.Ticket := (tickets.drop 126).take 4
def word317 : List PhaseDirect.Ticket := (tickets.drop 130).take 5
def word318 : List PhaseDirect.Ticket := (tickets.drop 135).take 8
def word319 : List PhaseDirect.Ticket := (tickets.drop 143).take 6
def word320 : List PhaseDirect.Ticket := (tickets.drop 149).take 10
def word321 : List PhaseDirect.Ticket := (tickets.drop 159).take 6
def word322 : List PhaseDirect.Ticket := (tickets.drop 165).take 4
def word323 : List PhaseDirect.Ticket := (tickets.drop 169).take 2
def word324 : List PhaseDirect.Ticket := (tickets.drop 171).take 2

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block007
