module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block013

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨3055,
    "4g fv a 6 0 i 0 @1,4 g @4,3 1 1 3 1 9 fv b 0 1 @d,4 0 @p,5 @j,4 b fv d c @g,4 f @16,6 1 0 3 1 d @j,7 g @j,7 1 @j,3 fw 0 3 @d,5 0 0 n @k,5 2 fw 2 \
      @g,7 @j,6 1 4 fw @1g,5 @h,a 8 fw z e @3f,6 j m @1e,4 4 7 1 d fx 9 @1y,6 l 0 f @30,5 6 1 2 fx b 0 @d,5 @l,4 @j,6 4 fx 9 9 @h,5 f @4l,6 0 3 1 8 \
      @12,3 1 @12,6 @j,8 b @j,4 @5n,f @2n,a @4l,4 1 6 8 @2n,6 @4y,5 @2n,6 @j,3 4 fx @6p,i @j,7 @6p,c fx 11 @24,4 i l @1r,6 1 3 @4r,4 12 @48,5 n @14,6 \
      @12,4 8 fx 1a @1l,6 0 i @2o,4 @12,4 d fy @8a,g fy @8a,g fy 2 b 1 @h,c 7 fy @8a,i fz @1y,g fz @1y,g fz 3 @1y,e 6 g0 j 4 @h,5 n @6j,5 0 1 5 g0 1c \
      a @h,4 k 0 h @x,5 2 5 1 9 g3 @2e,8 @1h,7 5 g3 @3w,g g3 4 8 @3a,9 @1y,4 9 g4 1d @1y,5 j 0 g @x,5 1 4 1 9 g6 b b 1 @4q,4 @gp,8 7 1 7 g6 d @1j,5 m \
      @b6,6 @j,4 9 g6 o c 1 @af,6 @30,7 g7 a 2 @1d,5 0 0 @6f,5 1 7 @j,3 @22,i g7 9 b @h,5 h 0 k @6x,5 5 1 a g7 @2l,i g7 g @12,g c g7 10 6 @e4,8 h @j,4 \
      8 @2n,3 1c d @2k,6 j @bj,5 1 4 1 e g7 1d @j,5 @1k,4 @j,4 2 5 1 e g9 z @6a,4 k @l,3 @dn,5 2 8 1 b g9 1f 9 @4m,4 n @1n,5 0 2 1 4 7 8 1 8 ga @e8,9 \
      @k,3 @26,5 8 ga 19 @j,g a gb s @8g,7 @fu,7 9 gd 1c @hc,6 @f8,7 @hc,4 gd @be,i ge @ix,9 @7x,5 7 8 1 4 ge d @5t,4 0 m @n,6 @j,4 7 ge d @34,6 h \
      @j,6 2 8 1 a gf @ex,g gf @cz,g gf @cz,g gg a 1 @ok,7 @30,5 0 7 1 4 gg h 8 @1h,6 f @k,4 @j,4 7 gg @e1,i gg 1k 1 @p3,4 m l 0 j i 0 0 3 @2,3 7 4 6 \
      1 d gg 1i @9g,4 f @9z,5 m @l,4 1 4 @n,3 e gg 1l 5 @7b,4 @j,3 @r,3 @n,9 d gh @3i,i gh @3i,i gh 10 @51,4 m @16,4 i @8m,6 7 gh 1j 7 @26,5 @97,4 j \
      @3i,9 c gh @3i,m @n,3 1 @4r,6 0 g f @n,9 c gi @he,i gi @gv,i gi p @gv,4 @u1,9 1 4 gi z @jx,7 i @xm,6 3 1 d gj 9 5 @5i,7 @22,8 4 gj @2l,i gj \
      @jz,i gj @34,i gj @jz,i gj @jg,i gj @jg,i gk 13 @y5,8 @1l,5 @109,4 gk @iv,i gk 13 3 @9s,4 n m @12,6 @gt,4 gk 1b @1l,g d gl @12,i gl @m3,i gl \
      @m3,k gm @38,i gm 12 @26,6 0 l @26,5 5 6 1 4 gm @38,i gm @n5,i gn 11 @1l,4 f m @3c,5 @f4,6 gn 1g 5 0 @1h,6 @am,8 c go @17o,6 @7f,6 @2n,5 e go 9 \
      @36,5 @h,3 @36,9 gp 0 @j,6 @24,6 0 @h,4 @8z,5 @h,9 c gp 7 @h,e e gu @in,i gu b a @d3,7 @3j,6 7 1 6 gu a 3 @va,4 @f9,7 @7t,4 6 gu h @mo,5 @bk,4 \
      @r9,5 8 1 9 gu @rs,6 j @j,8 4 @j,3 @n7,m gu 1j @9i,4 @xn,5 j k 0 3 2 4 2 8 5 7 @3x,3 1i 0 1 @b6,7 i h @n,3 8 3 5 @n,4 gv @4k,i gv @4k,i gv @mo,m \
      gw @hr,i gw @kv,g gw k 5 @18s,d 6 gw @lc,i gx @lc,i gx b @15u,g 6 gx @lc,i gx @3l,i gx @lc,i gx 11 @3n,4 @hk,4 @dd,5 @9u,4 gx @lc,8 @lv,6 2 4 1 \
      e gx 1f a @ti,6 @l,4 0 2 0 7 @9w,4 gy @103,g gy @1f0,g gy @1pp,g gz @1m0,i gz @9x,i gz @9x,i gz @eh,i gz b c 1 @24,6 @p,4 @j,4 8 gz h 7 @3l,6 \
      @9d,5 @2n,4 6 gz d 7 @2k,5 @2r,6 @24,4 8 gz @f0,m gz @f0,m gz 1j 3 1 0 f @80,5 j i @1a,4 4 6 6 8 1 d h0 @53,i h0 @53,i h0 @3i,i h0 @fj,m h1 \
      @d0,i h1 @6s,i h1 @6s,i h1 h 9 @6s,6 g @15h,5 1 7 @j,3 @1bz,i h1 1a @sh,7 @ch,5 @d0,4 a h1 1k b @1e,4 g @6n,5 @16h,4 2 4 @6o,4 h1 @7b,m h2 @hz,i \
      h2 @4z,i h2 d @11q,6 @va,4 @11q,7 h2 h @ub,7 @y1,5 @vv,5 h2 f @hz,6 @i,5 @j,5 c @12,3 @5i,g h3 b a 1 @1qv,6 @24m,8 6 h3 @9b,6 l @9b,8 6 @12,3 l \
      @8,3 n @uv,7 @hx,4 h3 @1l4,a @k,3 @n7,5 h5 @1d1,i h5 1c a @7k,d 8 1 b h8 @265,i h8 9 @1ln,5 @13,5 @12,6 5"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block013
