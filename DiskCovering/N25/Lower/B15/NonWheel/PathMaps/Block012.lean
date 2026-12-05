module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block012

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨2937,
    "4g eq u a 1 0 0 0 i @4,3 n @4,3 1 9 er b 0 1 f @a,3 @k,6 1 0 3 1 b er 9 6 @h,5 n 0 h @j,4 2 8 1 5 er d c @i,4 f @10,4 @12,6 d er m @j,3 @1w,4 \
      @k,7 8 es @1j,i es @1j,i es @1j,h 14 @h,e a et @42,i et @2j,i et b 3 @d,5 @5k,7 @j,3 7 et @32,i eu j 3 @d,5 l @12,5 0 1 2 eu s @10,5 g @k,5 @h,3 \
      d ew 9 @y,6 m @20,6 7 8 1 2 ew d @32,5 m @1f,5 @j,5 7 ew 12 @1j,7 i @1i,5 3 6 1 b ew 19 @j,g d ex 0 @24,6 @44,6 0 1 2 ex 2 b @a6,4 @j,8 1 7 ex 4 \
      8 @v,9 @an,5 ey 11 @1f,4 j l @5j,7 4 6 1 2 ey 1a @2h,7 j @4j,4 @j,4 d ez @2h,g ez @2h,g ez @2h,g ez @b,4 @6f,4 @6g,5 0 1 d f1 @6h,i f1 @6h,i f1 \
      m @1j,7 k @k,6 b f1 14 @h,e d f2 9 9 @a,5 @4g,4 @g,3 1 4 1 8 f2 @20,6 l @c6,6 1 0 6 1 7 f2 @20,g f2 @20,h 12 @40,5 k @3j,6 @40,5 f3 @2j,i f3 b 6 \
      @d,5 @1o,6 @j,4 a f3 @32,i f3 @2l,g f3 13 @2l,6 @e0,6 1 5 6 1 2 f5 @74,i f5 h 7 @92,6 n @m,3 @j,5 6 f5 @dl,i f5 @dl,i f6 @b4,g f6 3 @b4,e 6 f6 \
      @b4,g f7 @dl,i f7 @dl,i f8 @2h,g f8 @20,g f8 @d4,g f8 k 5 @3f,5 n @h,7 6 f9 @y,g f9 k @lh,f f9 @1f,h z b @2t,6 h @8x,4 1 2 5 1 a fa @3u,g fa \
      @6b,g fa @5a,5 @h,a 8 fb @9u,7 l 0 @bf,4 @bd,4 2 @j,a @6u,5 6 8 @j,3 @ad,8 f @6u,5 0 6 1 6 @j,9 @41,5 @12,4 6 fb @aw,9 @42,5 3 5 1 b fb z 1 1 \
      @2y,5 k @t4,5 @j,3 2 fb @9h,i fb @by,9 @1l,8 d fb @a0,i fc @4r,i @j,a @4r,9 fc @4r,i @j,9 @4r,a fc @48,i fc @3p,i fd @4r,6 @g,3 @4r,6 5 1 2 fd \
      @48,a @n,3 @j,4 d ff @b5,4 g 0 @kz,7 0 1 b ff i @1j,5 @av,a ff y e @1g,7 @y,6 d fg @y,g fg n @11t,7 @10,6 1 a fg @1f,g fi @ln,i fi b 9 1 @qb,4 \
      @4f,7 @j,3 5 fj @ea,g fj @g,8 @dt,7 5 fj @il,g fj z @2y,6 0 j @24,4 1 4 7 1 d fk a 6 @15m,7 @a2,6 3 1 9 fk @15t,i @12,a @rr,6 @12,7 @jq,5 @12,6 \
      @j,3 b fk @15t,i @j,7 g @j,7 1 @j,4 z 4 1 @20,5 m @al,5 5 7 1 5 fl @lv,g fl @lv,g fl o c 1 @u,7 @64,6 fl @lv,i fm @7l,g fm @7l,g fm @lv,g fm \
      @7l,i fn @hn,i fn b 9 1 @3f,6 @j,8 5 fn @zv,7 f @84,9 8 fn @8n,i @j,4 @84,f @2n,a @jr,9 @2n,a @j,8 5 fn @96,i @j,7 @96,c fn @96,i fn @pk,i fn \
      @lc,i fn 12 @5a,5 n @26,6 @24,4 8 fn @lv,i fo @7e,i fo @7e,i fo @7e,i fo b @gk,g a @24,a @6v,9 @24,a @6v,9 fo @6v,i @j,7 @6v,c fo @6v,i fo @co,9 \
      @16s,5 @ub,4 fo @6v,i fo @19y,6 j @3p,7 @wf,4 fo @7e,i fo @7e,j 19 @12,g a fp @h9,g fp @h9,g fp @1l0,g fp @h9,i fq @9v,i fq @9v,i fq @gq,i @j,4 \
      @gq,f @24,a @9v,9 @24,a @9v,9 fq @1i6,i fq @ae,i @j,7 @ae,c @1l,8 @1ot,7 6 8 @1l,3 @h9,i fq @ae,i fq @9c,i ft @yp,i ft b @x5,8 @7x,5 @j,3 4 fu \
      @9v,g fu 2 @9v,e 4 fu @yp,g fu @9v,i fv @yp,i fv @9c,i"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block012
