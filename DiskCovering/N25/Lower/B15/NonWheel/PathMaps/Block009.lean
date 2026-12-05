module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block009

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨2981,
    "4g c3 11 7 1 0 0 i g 0 0 m 0 0 0 1 1 3 1 8 c3 1d @a,3 @k,3 0 k @k,4 1 3 5 1 1 c3 1e @j,7 0 l @j,5 6 @j,3 1a d 1 @j,3 k @l,3 f @j,3 0 3 1 c @j,b g \
      @24,6 c c4 l 7 @h,4 0 n @1s,5 0 1 3 c4 1c c @9,4 f @2n,5 @1j,5 d @j,7 g @j,7 1 @j,3 c5 9 2 @22,4 0 l 0 j @1i,4 4 6 1 3 c5 b 7 1 @v,3 @1,3 @4p,5 \
      5 7 @j,3 9 d @4q,9 @4p,6 c c5 e @i,b @58,6 c5 f @3g,6 j 0 l @24,7 1 c5 h @j,6 @6a,7 5 7 @j,3 g @24,g e c5 h @j,6 @1m,6 @1l,4 e c5 @6t,i @j,b \
      @6t,8 c5 1j @j,3 l k @25,4 g f 0 3 0 6 1 3 3 5 1 8 c5 1k b 1 l 0 0 j @m,5 @n,6 4 6 @n,3 @1a,a f n @n,3 3 3 5 6 8 @1a,c @m,3 @n,4 4 6 @n,5 @2k,b \
      n 0 3 @2i,4 @1a,e @m,3 @n,4 @1a,6 c6 @an,g c6 @an,i @j,7 @an,c c7 i @an,4 @1h,4 @an,4 0 1 3 c8 @a2,9 @90,5 3 6 1 c c8 @8h,9 @j,8 e c8 w @8g,8 \
      @gd,7 c8 10 8 @c0,5 f @fv,5 @32,4 7 c8 11 @2j,5 @w,3 @d6,5 7 8 1 3 c9 @32,g c9 k 5 @e6,5 n @2j,5 0 1 6 c9 n c @5g,7 @y,6 a c9 z c @y,3 @u,3 i \
      @d9,4 @5j,5 @j,a g @jt,7 d ca 9 b @40,5 h @30,6 2 4 1 a @j,a @dj,5 2 5 @j,3 e @5l,5 @11,6 @12,5 e ca g @1l,g c @j,a @1l,8 c ca 1e @1l,7 0 k \
      @f4,4 @j,3 e cb 7 @gp,7 @56,7 1 cb @j7,6 @hp,7 0 @y,3 @6l,g cb @6l,g cb @6l,g cc @1f,g cd @b2,i cd @b2,i cd @b2,g cd @b2,i cd @b2,i ce @32,g ce \
      @40,g cf @pp,i cf @a2,i cf @on,i cf @a2,i cf @o4,i cf @al,i cg @92,g cg @4l,g cg @4l,g cg v @1f,e 1 cg z @72,4 @d,3 f i @g,4 @72,4 ch @1y,g ci \
      @up,i @j,a @a4,9 ci @tn,i @j,a @an,9 ci @an,g ci @an,i ci @an,i cj @44,g ck @h,g cl 0 @an,6 @h,a 5 @f,b @2y,4 cl @2x,4 @h,b e cl c @h0,6 @l,7 1 \
      c cm 9 @d,8 @4c,5 4 7 1 e cm a 6 @48,4 @1,3 @nn,8 9 cm b 0 1 @cm,6 @8j,8 b @12,a @o6,8 @12,5 @d,4 @12,7 @j,3 b @j,a @60,5 1 4 @j,3 @g,6 @36,b 1 \
      cm d @wc,6 @28,6 @qt,5 @j,7 g @j,7 @qt,4 @j,8 @5p,6 @24,4 d cm 15 b 1 0 m @2k,5 n @24,6 3 cm 1e a @6a,4 @j,3 @zk,4 @12,4 9 cn a 4 @po,4 @11,6 0 \
      1 2 8 1 7 cn b d 1 @zv,6 @p,4 @j,4 9 cn @dc,i cn @ct,i cn d a @21,5 @28,6 @1l,4 b cn @1eb,i co @9x,9 @49,6 3 co 3 @h,e 5 co 2 b @10,9 @h,4 7 co \
      4 @bw,5 @140,7 0 1 9 cp @be,i cp b b 1 @d,4 @ac,8 7 1 7 cp @9a,i cp d @22,5 m @q,6 @12,4 9 cp o @ne,4 @2k,6 @ny,4 3 cp o @10k,7 @40,8 cr @32,i \
      cr a @1f,8 @j,5 @ic,4 cr b 9 @3l,7 @96,5 @j,3 5 cr d 6 @z,5 @16,6 @j,4 7 cs @24,i cs b 9 @1au,4 @1,3 @gk,6 6 1 5 cs 9 @13,6 @1aa,4 @dx,6 8 cs \
      @h3,i @j,4 @gk,f @1l,8 g @gk,9 @1l,5 @h3,f cs @7t,i cs @4r,6 l @2r,6 @3p,4 7 cs @hm,i @j,7 @hm,c @j,8 @hm,b cs 12 @3p,5 n @14,6 @1ta,5 cs 15 a \
      @8b,4 @7d,4 @1fj,4 @8g,4 cw @eg,g cw @eg,g cw @dz,g cx @8t,i cx @pd,i cx @8a,i @12,a @pd,9 @12,4 @8t,f cx @7r,i cx @78,i @j,7 @78,c cx @ob,i cx \
      1c @ob,7 h @j,5 2 4 1 9 cy @1wc,i cy 9 4 @7a,5 m @10l,6 @j,3 5 cy @ou,i cy @ou,i cy @1wc,i cy @pd,i cy @pd,i cy @pd,i cz @ax,g cz @ax,g cz @ax,g \
      d0 @ax,i d0 @8t,i d0 @od,i d0 @od,g d0 @od,g d1 @86,i d1 a 2 @c8,5 @j,7 1 7 @12,3 @1pe,i"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block009
