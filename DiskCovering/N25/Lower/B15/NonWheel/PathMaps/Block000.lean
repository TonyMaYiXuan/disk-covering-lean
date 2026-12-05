module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block000

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨2959,
    "4g 7 b 0 1 g 0 @1,4 j @4,3 1 1 4 1 b 7 d c @g,4 g @h,4 @j,6 d 7 1e a 1 @z,6 g n @j,6 9 7 1d @j,7 h 0 @j,4 2 @j,3 a b 9 1 l @1h,5 f @1l,4 0 6 1 5 \
      d b 1 0 @2n,6 m @24,5 7 @j,3 d 7 @g,5 @n,6 @j,4 8 d j 3 @d,5 l @23,4 @25,4 g 0 @h,6 0 @h,9 @g,8 @j,6 1 5 g 2 b @3j,4 @h,9 7 g 4 8 @1c,9 @1f,4 9 \
      h @62,i h @62,i h @62,i h @62,i j @40,g @4x,7 @40,a j @40,g j @40,g k k @6d,f k o c 1 @f,4 @1w,9 l 10 6 @w,8 h @x,4 8 @j,3 1c d @v,4 h 0 j @15,4 \
      @3w,4 e m b 9 1 @99,4 @2k,6 1 7 8 1 5 m d @1l,4 0 m @31,6 @j,4 7 o @b0,i o 9 9 @h,5 g @7l,9 8 o @84,i o @24,6 l @1j,4 @1l,6 7 o @8n,i o 12 @5p,5 \
      k @38,6 @36,4 2 o 12 @2n,5 n 0 h @24,5 2 4 1 8 p @3p,i p @2n,i p @24,i q @1l,i q @5a,i q b 6 @d,5 @l,4 @j,6 a q @2n,i q @5a,i q 13 @36,6 @az,6 1 \
      5 6 1 2 q @5a,i q 19 @j,g a r 9 @ck,8 @48,8 2 r @4r,i r @4r,i r @4r,i r @4r,i r h d @g5,6 j @13,4 @12,4 c t n 4 @bh,6 @fq,8 t j 4 @10,5 n @fu,6 \
      1 5 t s @jm,8 @5q,6 9 u @1f,g u @y,g v z @5j,4 @g,3 @aa,a w k 1 @2f,5 l @1m,6 @h,3 x @hm,5 @13,4 @2x,4 1 e w z 8 @y,3 @mh,4 @qz,8 9 z @2y,g z s \
      @8j,7 @gh,7 a 11 @6t,6 @1x,7 0 1 e 11 @1f,g 11 @1f,g 12 @1f,g 12 j @4b,f 13 9 @4b,6 j 0 k @g,4 4 5 1 c 13 g @j,g e 14 9 @1j,6 k @2g,6 @j,3 2 14 \
      @1l,i 14 @1l,i 15 0 @1l,6 @4o,7 1 2 15 0 b @g,6 @h,7 a 15 6 @7w,9 @4j,6 15 7 @y,e c 16 @1w,g 16 @1w,g 16 @1w,g 16 @1w,g 17 @10p,i 17 @10p,g 17 \
      1c @kd,5 f 0 i @tc,5 0 3 1 d @j,7 g @j,7 1 @j,3 1a @rr,i 1a a @13t,g 4 1a @mh,i 1a h @dw,4 @26,5 m @12,6 7 1a 11 @fw,5 l @gc,7 4 6 1 2 1a @11g,i \
      1a @11g,i 1a 1k 1 @3p,4 m l 0 j i 0 0 3 1 3 1 7 4 6 @2r,3 1i @7c,4 g @yq,5 m @n,3 7 2 4 @n,3 e 1a 1l 5 @29,4 @j,3 @r,3 @n,9 d 1b @53,i 1b @4k,i \
      1b 10 @130,4 m @pe,4 i @7q,6 @j,9 g @j,6 @3i,4 1b 1j 7 @2p,5 @8b,4 j @41,9 c 1b @41,m @n,3 1 @5a,6 0 h g @n,9 c 1c @17e,g 1c 2 @g,7 @j,6 1 4 1c \
      @17e,g 1c @17e,g 1c z @16x,7 i @ub,6 3 1 d @j,a @ts,6 @j,3 1d @18g,g 1d p @fl,4 @1z,6 @dm,4 4 1d @20,i 1e @18g,i 1g @xw,7 m @18g,9 2 1g @18g,i \
      1g 13 @gp,6 i @m0,6 0 3 1 b @j,7 g @j,7 1 @j,5 3 @64,4 n m @j,6 7 8 1 4 1g 1b @1l,g d @j,7 @1l,b d 1i @10j,i 1i @it,i 1i @10j,i 1i @48,i @j,7 \
      @48,c 1i @18z,i 1i @15t,i 1i @5a,i 1i @5a,i @j,7 @5a,c 1j @48,i 1j @36,i 1j @2n,i 1k @1l,i 1k @1ak,i 1k 12 @1l,6 0 l @1l,5 @j,3 4 1k @48,i @j,7 \
      @48,c 1l @1b3,i 1l b @1ax,6 @1nt,6 @j,4 4 1l @ak,i 1l @1b3,i 1l @4r,i 1l 11 @48,4 @16n,4 @36,6 7 @24,3 1g 5 0 @3l,6 @hf,8 c @j,a @jf,8 c 1o 2 6 \
      @lf,9 @p,3 1 2 1o 0 @6a,5 @f,6 @jf,4 1o 0 @zy,7 @h,7 c 1o 7 @h,e e 1p @1w,g 1p @1w,g 1p @1w,g 1p @1w,g 1q @11u,i 1q @11u,g 1q @11u,i @j,7 @11u,c \
      1u @s7,g 1u @s7,g 1u 3 @s7,e 6 1u @s7,g 1v @y4,i"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block000
