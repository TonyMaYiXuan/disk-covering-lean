module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block001

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨2965,
    "4g 1v b a 1 m 0 @1,4 g @4,3 1 1 7 1 6 1v 11 3 @b,3 j l 0 0 n @j,4 4 6 1 2 1v 1k 1 1 @w,3 m l 0 j i 0 0 3 1 3 1 7 @n,3 d 1w a 1 @1j,5 @q,3 @1p,7 4 \
      1w @28,i 1w 1j 7 0 0 l @l,3 g 0 i j @1p,9 c 1x 0 @2v,4 @1,4 @2v,4 0 1 2 1x 2 @g,7 @j,6 1 4 1x 3 b 1 @h,c 6 1x 4 8 @1c,9 @1f,4 9 1x z c @y,3 l 0 \
      0 i f @g,4 0 3 1 d @j,a @3l,6 @j,3 1y k @2y,6 l @2y,8 1y p b @1z,9 l @2y,4 1y k 5 @2y,5 n @f,4 @2y,4 1y @2h,i 20 @4d,9 @10,6 e 20 3 c @j,c 1 2 \
      20 2 8 @4w,9 @2f,5 20 0 @2f,6 @1f,8 6 21 @1w,g 21 @1w,g 21 @1w,g 21 @1w,g 25 @8o,g 25 @8o,g 25 @8o,g 25 @2t,a @h,5 8 26 9 @7m,8 @67,6 6 1 2 26 b \
      0 @d,5 @2w,6 @j,4 4 @12,a @eh,5 6 8 @12,6 @8o,9 @j,5 4 26 @ed,i 26 @ed,i 26 h 7 @44,6 f @5z,5 0 6 @j,b @ae,5 @24,4 6 26 d 7 @21,5 @28,6 @1l,4 8 \
      26 @i6,i 26 @i6,m 26 1j 3 1 0 g f @4b,4 @o,3 3 0 6 1 3 @n,9 f n @n,9 @l,3 6 8 @1a,8 @n,9 @18,4 @n,4 27 @7u,i 27 @7u,i 27 @6s,i 27 @6s,i 27 @6s,i \
      27 @69,i 27 11 @12,4 @h4,4 @24,5 0 3 @j,9 @6c,4 @12,5 @j,4 @n9,m 27 1k 9 @2k,4 f @m,5 @6s,9 c 28 @f8,g 28 @f8,g 28 @f8,g 28 @f8,g 29 @7e,i 29 \
      @7e,i 29 @6c,i 2a @1l,i 2a @1l,i 2a @1l,i 2b @12,i 2b @12,j 15 @f,3 g 0 i @93,4 @7x,7 2c @36,i 2c @24,i 2c @24,i 2d @1l,i 2d @1l,i 2d @1l,i 2f \
      @dq,i 2f @d7,i 2f l 0 1 @99,4 k @9j,6 1 4 2f @jx,6 @g,3 @jx,6 5 1 2 2f 1c @ah,5 f 0 i @13,4 @ve,5 @j,7 @6c,4 @j,4 @xv,4 2g @22,g 2g @22,i 2g \
      @22,i @j,7 @22,c 2h 15 b @8p,4 @4m,4 @j,5 7 1 4 2h 1a d @68,4 k 0 i @6y,4 @1l,4 c @j,b g @1l,6 c 2i @3n,g 2i @3n,i 2l i @j,5 @4,3 @hk,7 2m 10 \
      @h,6 m @gl,6 7 8 1 2 2p @1s,6 @9t,7 0 1 e 2p @z7,g 2p @z7,g 2p @2f,g 2p n c @c,7 @l,4 0 1 a 2q @2d,g 2q @121,g 2q @2u,g 2q @2u,g 2r @2u,g 2s \
      @59,i 2t @10,g 2t @3u,g 2w @80,7 j @3u,8 2w o 9 1 @u,7 @3u,6 2w z @1c6,4 @qe,4 @jo,4 @a7,4 7 2x @2f,g 2y 10 @10,4 m @b4,4 i @10,7 2y @3y,i 2z \
      @1j,g 30 @10,7 @2l,4 @k0,7 @j,b @rs,5 8 1 2 31 @1j,g 32 @1j,i @j,b @1j,8 32 1c a @1b,4 n 0 h @1o,4 1 2 8 1 b 33 9 @6l,8 @x5,5 4 7 1 e 33 b 0 1 \
      @n4,6 @66,8 b @j,4 @ly,6 @j,5 1 @j,d @3r,4 1 1 4 @j,3 d @jj,6 @10,4 @jj,7 @j,7 g @j,7 @jj,4 @j,8 @9c,6 @1l,4 d 33 13 @qt,5 j m @i0,7 7 1 2 33 18 \
      @48,8 0 m n @j,5 4 33 u a @dr,4 @23,4 @13,5 9 35 w d @44,8 @ru,5 e 35 1c @1ni,5 @m4,4 @ac,4 1 7 1 9 36 @68,i 36 @68,i @j,4 @68,f @j,a @68,9 36 \
      @68,i @j,7 @68,c @j,8 @68,b 36 m @gz,7 @13,7 8 36 12 @6p,5 k @64,4 @ei,7 36 13 3 @66,4 n m @pr,5 @j,4 4 38 @58,i 38 @3n,i @j,7 @34,c 38 @34,g 38 \
      @9t,6 k @1l4,7 5 6 1 2 38 12 @34,6 0 l @34,5 @j,3 4 38 14 @1j,e a 38 1b @66,8 @10,5 @66,4 3a b 6 1 @m8,6 @ab,5 @22,4 3a 9 @22,5 @h,3 @22,9 3c 2 \
      6 @q3,9 @x0,4 2 3c 0 @10,6 @vx,7 @y,3 0 @cc,6 @h,8 c 3c 7 @h,e e 3c z @1fn,5 0 0 f @153,8 8 3e @ca,i @j,4 @ca,f 3e @84,i @j,7 @br,c 3e @ge,g 3h \
      @2l,i @j,4 @2l,f 3h @2l,i @j,7 @2l,c"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block001
