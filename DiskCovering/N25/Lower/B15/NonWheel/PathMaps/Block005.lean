module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block005

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨3003,
    "4g 80 1b c 0 @1,3 g i 0 k @7,3 1 1 3 1 d 81 b 0 0 f @l,4 0 l @j,4 0 6 1 4 81 9 9 @h,5 g 0 j @12,5 4 1 8 81 b 6 @d,5 @l,4 @j,6 a 81 d 6 @1i,5 \
      @1p,6 @1l,4 7 81 h d 1 @e,5 j @13,4 @12,4 c 81 1g 5 0 @32,6 @14,4 1 0 3 @j,c @24,6 @j,3 82 @35,6 @l,3 @3p,5 5 6 1 e 82 @t,4 @j,d 1 82 @36,i 82 \
      12 3 @36,4 n 0 l @5t,5 5 6 1 4 83 @24,i 83 9 @12,5 @h,3 @12,a @2n,i 83 @2n,i 84 0 @1l,6 @14,4 @k,4 4 84 0 d @g,6 @h,7 c 84 @1g,5 @g,8 0 1 1 84 7 \
      @y,e e 85 @1w,g 85 @1w,g 85 @1w,g 85 @1w,g 86 1c @c8,5 f 0 i @4v,4 @92,4 d @j,7 g @j,7 @cr,4 86 1c a @2y,4 j 0 h 0 n @j,3 2 4 1 9 @j,7 k @j,8 5 \
      1 9 8b a 3 @e,3 @1,4 @i,3 @j,3 8 1 6 8b h @12,5 0 @12,8 8 @12,3 @24,i 8b 1i @z,5 @cb,4 m n 0 3 2 8 3 5 5 7 1 1 8b 1j 9 0 @h,4 0 h 0 j k @n,3 4 2 \
      8 @n,3 e @1a,3 1 0 0 n m 0 k 0 i h @1a,9 e 8c 1c @2x,5 @1x,5 0 0 1 3 5 1 1 8d 2 @6l,7 @43,6 1 4 8d 3 b @8i,7 @h,6 6 8d 4 8 @4w,8 @7k,5 9 8d z c \
      @y,3 l 0 0 i @gm,8 d @j,a @gm,8 d 8e d @1j,5 m @dn,6 1 1 7 1 9 8e p b @21,9 @8n,4 4 8e k 5 @30,5 n @eg,5 0 1 6 8e @2j,i @j,a @2j,9 8f 9 5 @1w,5 \
      m @jo,7 7 1 4 8f b 2 @d,5 @l,4 @j,6 6 8f 9 @32,4 @7u,4 @hk,5 2 5 1 a 8f @44,i 8f g @12,g c 8f 11 @46,4 h n @ph,7 @bo,4 8f 1d @es,5 h 0 j @55,5 2 \
      4 1 e 8g @8n,9 @58,6 e 8g 2 8 @8p,9 @66,5 8g 0 @66,6 @y,8 6 8g 7 @1f,e 1 8h @1w,g 8h @1w,g 8h @1w,g 8h @1w,g 8l @ch,g 8l @ch,g 8l @j0,5 @h,a 8 \
      8m @vq,i @j,4 @bd,9 0 1 6 8 @j,3 @iz,i 8m b c 1 @12,6 @p,4 @j,4 8 8m h 7 @32,6 f @m5,6 6 @12,3 @j,8 @d3,5 @24,4 6 8m @iv,m 8m 1j 3 1 0 g f @39,4 \
      j i 0 3 0 6 1 3 4 6 1 d @n,5 f @ao,5 @n,5 @l,3 6 8 @n,7 g @n,9 @18,4 @n,4 8n @5q,i 8n @45,i 8n 11 @j,4 @gn,4 @f5,5 0 3 1 8 @j,7 g @fo,8 @j,4 1k \
      9 @1e,4 f g 0 i j 0 @41,9 c 8o @9w,g 8o @9w,g 8o @9w,g 8p @46,i 8p @is,i 8p @9w,i 8p @9w,i 8p @5r,i 8p h 9 @j,6 g @qy,5 1 7 @12,3 d @130,5 n \
      @28,6 @1l,4 a 8p 1a @j,6 @jd,5 @jb,5 a 8p 1k b @1e,4 g @ax,5 0 3 1 7 2 4 @ay,4 8p @bl,m 8q @5i,i 8q @ot,i 8q @4g,i 8r @1l,i 8r @12,j 11 @6g,5 j \
      @oa,8 4 1 e 8r @4z,i 8s @24,i 8s @24,i 8s @24,i 8s 15 d @22,6 @nh,6 @9q,4 8t l 0 1 @a4,4 @165,6 0 1 4 8t @15p,a @k,3 @vm,5 @j,7 @15p,4 @j,4 \
      @vm,4 8u @fy,i @j,7 @fy,c 8u 1a @1he,5 k 0 i @4w,4 @1gv,5 @j,b @1hx,5 @j,3 8v @3n,g 8v @3n,i @j,7 @3n,c 8w @2l,i @j,b @2l,8 8x @2l,g 8x @2l,i \
      @j,7 @2l,c 8y 10 @d1,4 @17a,5 @22,5 7 1 4 90 w @1v,6 j @69,8 90 10 @119,4 m @3i,4 i @22,6 7 90 1c a @bx,d 8 1 b 92 @12u,9 @1q7,5 @cg,4 @j,a \
      @13d,9 92 e @11s,9 @bx,8 92 @13d,9 @1l,8 c @j,a @13w,9 92 1e @1l,7 0 k @cz,5 5 1 e 93 @4o,6 @dh,6 @k,3 e 93 @11h,g 93 @11h,g 93 n c @z3,7 @3k,6 \
      a 94 @1f,g 94 @1f,g 94 @12w,g 94 @9v,7 @176,5 @3b,4 94 z @pf,4 j 0 0 g @rj,8 a 96 @90,g 96 @90,i 96 @90,i 98 @90,i 98 @8h,i 98 @8h,i 98 1j b 1 0 \
      k @f,3 h @1ks,4 @qu,8 6 9a @4r,g 9a v @h,e 1 9a z @48,4 @ze,4 i @g,4 @48,4 9a @5r,i 9c @5r,g 9c @5r,i 9c @5r,i 9e @58,i 9e @58,i 9e @58,m 9h \
      @21d,7 j @37,6 4 7 1 e 9h b 0 1 @sw,6 @4t,8 b @j,4 @123,6 @j,5 1 @j,d @288,8 b 9h @g,6 @24,b 1 9h d @m7,6 @1j,4 @m7,7 @j,7 g @j,7 @m7,4"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block005
