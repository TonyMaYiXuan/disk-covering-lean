module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block014

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨3113,
    "4g h8 d c 0 @1,3 f i @6,4 0 1 0 3 1 d h8 u a 1 @c,3 @i,4 n @k,4 9 h9 b 0 1 f @w,5 @k,4 @10,4 b h9 9 6 @h,5 n 0 h @j,4 2 8 1 5 h9 @22,i h9 m @j,3 \
      @1w,4 @k,7 8 ha @1j,i ha @1j,i ha @1j,h 14 @h,e a hc a @g,6 0 0 m @g,4 7 8 1 3 hc d @2j,5 m @n,6 @j,4 7 hd @5j,4 @1,7 @n,3 1 3 hd 2 b @j,9 @h,4 \
      7 hd 4 8 @c,7 @1i,6 9 he 9 4 @2f,7 @6p,4 1 0 7 1 3 he h 8 @1h,6 f @31,4 @j,4 7 he 10 2 @j,3 n 0 l 0 0 j @j,3 4 6 @12,3 1d @8l,5 j 0 g @2i,5 1 4 \
      @24,3 1k 1 @8n,4 m l 0 j i 0 0 3 @2,3 7 4 6 1 d he 1i d @25,4 g 0 j 0 l m @l,4 1 4 @n,3 e he 1l 5 @25,4 @j,3 @r,3 @n,9 d hf @41,i hf a 4 @8v,5 \
      @bj,7 2 8 1 7 hf b d 1 @5h,6 @9k,8 9 hf 9 @2v,4 @8j,4 l @j,4 3 6 1 c hf g @j,g e hf @65,i hf d a @2k,5 @2r,6 @24,4 b hf 10 @87,4 @3n,5 i @bo,6 7 \
      hf 1j 7 @4t,5 @k,3 i j @65,9 c hf @65,m @n,3 1 @7e,6 0 g f @n,9 c hg b b 1 @ch,4 0 0 g @2z,4 1 7 1 7 hg d @b6,5 m @h,4 @j,6 9 hg o b @bo,9 l \
      @54,4 hg z c 1 @b,5 i @7o,6 3 1 d hh 13 @g6,8 k @ir,8 hh 12 9 @84,6 g j @22,5 4 1 8 hh 15 a @5j,4 @23,4 k @fr,7 hh 1b @1l,g d hi @gt,i hi h 7 \
      @87,6 n @87,5 @j,3 6 hj @gt,g hj 3 @gt,e 6 hj @gt,g hk @cs,i hk b a @76,7 @j,8 6 hk @gt,i hk 1c @gt,7 h @2i,5 2 4 @24,3 @gt,m hl @2r,i hl @2r,i \
      hl b 7 1 @6n,4 @6a,7 5 @12,4 9 7 @56,7 @g2,8 @12,3 @gl,h hl @gl,i hl @gl,i hl @g2,i hl @fj,m hm @dq,i hm @dq,g hm k 5 @9k,5 @7m,5 @9k,4 hm @e7,i \
      hn 9 @8k,4 @l,4 @do,5 @8k,4 hn @6c,i hn b 2 @h5,5 @j,7 1 7 1 6 hn 9 @32,4 @6a,4 @e7,5 2 5 1 a hn h @5t,6 @jn,4 @24,6 e hn @4n,i hn g @1l,g c hn \
      1d @1l,5 h @1l,7 2 4 @1l,3 @j,8 k @j,6 5 @j,3 1f @hw,5 f @14,5 0 2 0 7 @cu,4 hn 1i @2p,4 @sc,4 @7z,c 9 ho @gy,9 @6z,6 e ho 3 @q7,7 @7x,8 ho 0 \
      @7x,6 @y,8 6 hp @if,g hp @if,g hp @kx,5 @h,a 8 hq @kw,9 @ci,5 6 8 1 3 hq @g7,i hq @g7,i hq @ly,a @3x,4 6 8 @j,3 d @g7,5 m @17z,6 @12,4 8 hq \
      @k0,i hq @jh,m hq 1i @d5,5 k 0 i 0 f n @n,4 3 5 6 8 1 b @n,3 @2s,4 f @n,3 k l @n,9 d hq 1j 3 1 @14,4 @dx,4 i @n,4 4 6 @n,4 hr @5q,i hr @5q,i hr \
      @5q,i hr @fl,i hr @lx,i hr b @131,g 8 hr @lx,i hr @lx,i hr @8d,i hr @8d,i hr @mz,i hr 11 @1l,4 @ks,4 @48,5 0 3 @12,3 @ni,m hr @8w,m hr 1l 4 @i,3 \
      @8s,4 n f @a6,5 @n,5 c hr 1k 9 @3u,4 @9k,4 j @n,5 @8w,5 c hs @8w,i hs @mw,i hs @5q,i hs h 9 @j,6 g @10k,5 1 7 1 8 hs 1a @137,7 @ks,5 @lu,4 a hs \
      1k b @v,4 g @i,3 k 0 @18p,4 2 4 5 7 1 e hs @dg,m ht @3x,i ht @rv,i ht @ca,i ht @4z,i ht @ct,i ht d @br,5 @17l,5 @17n,6 e ht @se,i ht @6k,i ht h \
      @61,5 @6k,4 @61,4 1 4 1 a ht f @sx,6 @i,5 @j,5 c @12,3 @7m,g ht 1l @he,5 i @1en,5 @ca,9 @n,3 @bn,l hu @73,i hu @6k,i hu @4g,i hu 11 @g,4 h \
      @1n4,4 @6k,5 4 1 e hu 1k d @ky,4 k j 0 h @1nk,4 @ah,7 a hu @fo,m hv b a 1 @uq,5 @m8,7 6 1 6 hv @j2,6 l @j2,8 6 1 8 hv l @j,3 k @1cz,9 1 3 hv 1c \
      @1fy,6 @cn,4 @13v,7 hw @22,i hw 9 @kl,5 @8b,b 9 hw @d2,i hw @6i,i hw @oa,9 @p,4 1 3 5 1 c hw @cj,i hw @ot,9 @12,8 e hw @d2,i hw @5r,i hw @cj,i \
      hw 12 @u3,5 k @px,6 @u3,5 hw 1a @1qk,4 @j,3 i @5u,4 @6c,4 c hw @15g,k hw @dn,m hw @163,m hw 1j d 1 @av,4 @aw,e 8 hw 1k b @8u,4 j @m,5 @px,9 8 hx \
      @ya,7 l @9h,9 3 hx @a0,i hx @a0,i hx @9h,i hx @8y,i hx @8y,i"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block014
