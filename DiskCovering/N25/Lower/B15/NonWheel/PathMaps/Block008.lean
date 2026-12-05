module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block008

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨3145,
    "4g bf 15 b 1 0 l 0 k 0 0 0 n 0 0 1 5 6 1 3 bf 1b c @e,3 0 f i @m,5 1 0 3 1 d @j,7 g @j,7 1 @j,3 bg a @z,3 @l,4 0 l @12,5 6 1 3 bg 9 9 @h,5 g 0 j \
      @12,5 4 1 8 bg b 6 @d,5 @l,4 @j,6 a bg 9 2 1 @1j,6 @12,5 4 @1l,4 @21,6 @h,3 @24,5 @j,3 1 bg h d @k,b @j,4 e bg d 6 @1k,5 @19,6 @36,4 7 @12,3 \
      @24,5 0 j @2o,4 @2n,4 c bg 1g 5 0 @4n,6 @14,4 @5a,4 @j,b @3p,6 @j,3 bh @4q,6 @l,3 @36,5 5 6 1 e bh @t,4 @j,d 1 bh @36,i bh @8g,i bi 0 @4r,7 @m,5 \
      0 1 c bi @1i,5 @g,8 0 1 1 bi 7 @y,e e bi 15 a 0 0 m @1u,4 @i,4 1 7 8 1 3 bj 1 6 @5n,6 @k,7 3 bj @2f,g bj @2f,g bj @2f,g bk a @46,5 @1,3 m @g,4 \
      @2f,4 bk h 7 @2f,6 n @k,4 @j,4 6 bk 1i c @j,3 m l 0 i 0 f n 0 3 0 3 3 6 @n,3 b @n,3 @13,4 f @n,3 l m @n,9 d @1a,b g n 0 3 1 @1a,e g @1a,7 @n,7 d \
      bm @5g,9 @80,6 3 bm 3 b @j,9 @h,4 6 bm 4 8 @c,7 @5i,6 9 bn 10 @eo,4 n @ae,4 j @eo,7 bn 1c a @1h,4 j 0 h @1g,5 2 4 1 9 bo b 7 1 @6w,6 @63,5 5 7 1 \
      3 bo 9 7 @2f,7 h @j,4 2 8 1 6 bo b d 1 @2i,6 @j,8 9 bo 9 @85,6 i @d3,6 3 6 1 c bo @t,4 @8n,6 @7o,4 5 7 1 1 bo g @12,g e bo d a @2m,5 @19,6 @24,4 \
      b bo 1e @11,7 @6s,4 @12,5 1 bp @6p,g bp @68,g bp k 5 @10,5 @6a,5 @76,4 bp z @9e,4 @d,3 i @iq,8 d @j,a @iq,8 d bq d @20,5 m @ie,6 1 1 7 1 9 bq o \
      b @2i,9 @lx,4 3 bq @2j,g bq @2j,i @j,a @2j,9 br @oy,i br @9r,i br b 2 @mo,5 @j,7 1 7 1 6 br 9 @3l,4 @9p,4 @sn,5 2 5 1 a br @qj,i br @9r,i br \
      @r2,i br @68,i br g @2n,g c br 1d @1l,5 h @1l,7 2 4 @1l,3 @j,8 @q1,5 @12,4 e bs @ar,9 @7c,6 e bs 3 8 @bc,9 @8a,5 bs 0 @8a,6 @y,8 6 bs @fw,6 @h,9 \
      1 bu @n0,i bu @n0,i bu @lq,6 k @n0,a 5 @lq,4 @n,3 @13,4 @n0,4 k @n0,6 @n,4 d @1a,7 @oa,g @1a,b @oa,c @2k,b @oa,7 @2k,c @oa,4 @2k,4 @n,7 @2k,c \
      @pk,c @1a,b @pk,c bv @iv,g bv @pk,g bv @15u,5 @h,a 8 bw @15t,i @j,4 @hr,9 0 1 6 8 @j,3 @84,8 f @a1,5 0 6 1 6 @j,9 @if,5 @12,4 6 bw @ro,i bw \
      @5c,5 l @6m,5 f 0 3 @2n,4 3 5 1 b @n,3 @25,4 @6m,5 l @n,9 d bw 1j 3 1 @14,4 @j8,4 i @n,6 4 6 @n,3 @1x,a @b3,8 6 8 @1x,8 @b3,6 @1x,4 @n,6 @1x,6 f \
      n @1x,9 3 4 6 @n,5 @3u,b @ag,7 @1x,b @3u,8 @n,7 @3u,7 @1x,9 @3s,4 @n,4 bx @8e,i @j,4 @8e,f bx @o7,i bx @xy,i bx b 4 @d,5 @1r,6 @j,4 8 bx @xy,i \
      bx @o7,i bx @xy,i bx @bk,i @j,9 @bk,a bx @z0,i bx 11 @12,4 @ug,4 @4r,5 0 3 @3p,3 @j,6 g @sy,8 @j,4 1d @35,7 @3p,6 3 5 @3p,3 @d5,m bx 1l 4 @i,3 \
      @97,4 f g 0 @n,9 c bx 1k 9 @3q,4 @dt,4 j @n,7 4 @65,4 @d5,m @1x,a n f @1a,4 @n,6 @1x,8 @dt,4 @1x,5 @b8,6 @1x,c @d5,c @1x,b @3u,4 @n,7 @1x,9 \
      @3u,7 @d5,7 c by @my,g by @my,g by @my,g bz @ek,i @j,4 @ek,f bz @128,i bz @bx,i @j,9 @bx,a bz h 9 @j,6 g @ac,5 1 7 @36,3 1a @1qo,5 @g4,4 @o0,4 2 \
      4 1 a bz 1k b @v,4 g @i,3 k @5r,4 7 2 4 5 7 1 e bz @o0,m @n,6 @mq,h @n,7 @lg,g c0 @69,i @j,4 @69,f c0 @19j,i c0 @lc,i c0 @lc,i c0 @190,i c0 \
      @kt,i c0 @190,i c0 @8w,i @j,9 @8w,a c0 @i2,m @n,a @gs,d @n,b @fi,c c1 @77,i c1 @3i,i c1 11 @g,4 h j @12,7 @1bz,4 c1 @bv,i c1 @mq,m @n,3 @bv,k c2 \
      l 7 @1yp,5 @1nm,7 1 3 c2 1c @2b4,6 @25g,6 @1kl,5 @j,7 @1n,5 @1kl,7 c3 @ua,9 @1gd,5 @6q,4 @j,a @ut,9 c3 @ua,9 @12,8 e @j,a @ut,9 c3 @t8,i"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block008
