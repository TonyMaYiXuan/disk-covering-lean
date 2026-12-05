module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block010

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨3009,
    "4g d1 9 4 1 0 @1,3 m 0 k @6,3 1 5 7 1 5 d1 h @h,4 @1,3 k @m,3 @j,5 1 d1 d 8 @11,5 g @o,5 1 1 7 1 9 d1 g b @d,5 h @1l,6 2 5 1 c d1 1d d @i,6 j 0 l \
      @j,4 4 1 e @j,9 k @j,6 5 1 e d2 @2m,7 0 @i,4 @k,3 e d2 3 8 @3n,5 @j,7 1 3 d2 7 @y,e 1 d2 o c @y,3 @d,5 0 n @43,4 d3 @1d,9 @h,6 3 d3 3 @h,e 5 d3 \
      c @h,e 8 d4 9 @d,6 j @5x,4 0 1 4 7 1 e d4 a 0 0 f @2w,9 1 0 6 1 3 d4 b 9 1 @2w,6 @p,4 @j,4 5 d4 9 @1m,6 f 0 i @j,5 3 @24,3 b 0 1 @1l,6 @j,8 b \
      @j,4 @7y,6 @j,5 1 @j,4 a @3f,5 @2n,8 6 8 @2n,c @p,4 @j,4 5 d4 @1i,6 @48,b 1 d4 d @59,5 f @22,4 @2n,6 d @j,7 g @j,7 1 @j,4 12 @48,5 n @l,6 @j,4 8 \
      d4 15 b 1 0 m 0 j @6s,7 4 7 1 3 d5 @6c,i d5 @6c,i @12,4 @4r,f @12,a @4r,9 d5 b 7 1 @dp,4 @fi,4 @ex,6 3 d5 @fz,i d5 b 4 0 @g2,6 @1l,5 2 8 1 8 d5 \
      9 @ee,5 0 i @2n,6 3 6 1 c d5 @h1,i d5 g @12,g e d5 d a @21,5 @19,6 @24,4 b d5 1d @11,7 @1l,6 3 5 @1l,3 1e @ah,8 l @j,5 6 1 1 d6 @dq,i d6 @7e,i \
      d6 @7e,i d6 @dq,i d6 b 6 @d,5 @12,8 3 1 a @24,4 @8g,f @24,a @8g,9 d6 a 2 0 @da,6 @3p,5 1 7 @j,3 @dq,i d6 @dq,i @j,7 @dq,c d6 h 9 @l0,6 g @6v,5 1 \
      7 @48,3 @e9,i d6 @e9,4 l @e9,a @6c,4 19 @12,g a d6 1a @j,7 @q2,4 @q0,5 a d6 1i e 1 0 0 m @1n,4 h g 0 3 1 7 2 4 4 6 @3a,3 1l 6 @z,4 l m 0 g h 0 \
      @n,9 e d6 1k b @3q,4 @k,3 j k @n,7 5 7 1 e d7 @9u,i d7 @9u,i d7 @9u,i d7 @9u,i @12,8 g @nk,9 @12,b @91,4 @5m,5 @36,4 @aw,f @36,a @aw,9 d7 @jc,i \
      d7 @jc,i d7 @ia,i d7 h d @ad,6 i @49,4 @48,4 c @j,b g @3p,6 c d8 @h8,9 @3p,5 @81,4 @j,a @hr,9 d8 @7x,i d8 @7x,i d8 @f4,9 @24,8 1 @j,a @fn,9 d8 \
      11 @h,4 h @be,4 @j,4 @12h,4 d8 @e2,i d8 17 @1l,8 0 m n @su,6 d8 @e2,i d9 @4r,i d9 @36,i d9 l 7 @7t,4 @a5,7 0 1 3 d9 j @8x,6 n @8x,5 0 1 5 da \
      @ro,9 @9e,5 3 5 1 c @j,a @s7,9 da e @11,b @qm,6 da @s7,9 @1l,8 e @j,a @sq,9 da @ro,i db @56,i db @56,i db @56,g db @56,g dc @20,i dc @20,i dc \
      @20,g dc @20,g dd @20,i dd a @k9,g 9 dd @18c,i @12,a @k9,8 @12,5 @18v,f dd @44,i dd @u3,i @j,7 @u3,c de a @13l,g 7 de b d 1 @5l,6 @p,4 @j,4 9 de \
      @bx,i de @av,i de @13l,i de @be,i df @1i7,g df @1i7,g df 2 b @10,9 @h,4 7 df 4 @1nm,5 @9q,7 0 1 9 dg @9a,i dg b b 1 @d,4 @88,8 7 1 7 dg @7p,i dg \
      @1po,i dg o @1po,4 @tl,9 1 3 dg @1n5,g dh @4y,g dh @4y,g dh @4y,g di @4h,i di @ro,i di @ro,i di @ea,i @j,4 @dr,f @24,4 @yj,f @24,a @yj,9 di \
      @74,i di d 6 @1i,5 @2r,6 @36,4 7 di @fc,i @j,7 @fc,c @1l,8 @3a,6 @2n,4 7 dj @5t,i dj @5t,i @12,4 @4r,f @12,a @4r,9 dj @hz,i dj @hg,i dj @hg,i dj \
      @5t,i @j,8 @4r,c @ii,i dj @1m3,i dj @j1,i dk @co,i dk @6v,i dk @6v,i dk @1bq,i @1l,4 @7e,f @1l,a @7e,9 dk @1lk,i dk @kb,i dk @d7,i dk @7e,i"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block010
