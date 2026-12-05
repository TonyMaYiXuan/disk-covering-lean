module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block004

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨2917,
    "4g 66 10 4 0 0 0 j 0 m 0 0 g 0 0 1 1 7 1 3 67 i 6 1 0 0 h @n,3 l @4,3 0 1 7 67 j c @9,4 @j,3 j @h,5 b 67 y @f,b @h,3 e 68 9 9 @a,5 f 0 i @g,4 0 3 \
      1 8 68 @10,h @2y,i 69 @1j,i 69 b 0 1 f @l,5 @j,8 b 69 @22,g 6c 9 a @40,7 @10,5 2 3 1 9 6c g @j,g b 6g 4 d @i,6 @1j,8 6g c 1 1 @d,7 @m,4 1 8 6g 8 \
      b @d,8 @y,5 a 6g 5 @h,e c 6h 0 8 @1d,a @7f,4 6h @2d,g 6h @1w,g 6h @1w,h z @6w,6 0 m g @g,4 @6w,4 6i @2f,g 6i @2f,g 6i 7 @y,e 9 6i @2f,g 6i @2f,i \
      6j @2f,g 6j @2f,g 6j @2f,g 6j 6 @8o,6 @10,7 1 b 6k @1f,g 6k @8m,g 6k @6q,g 6k @4b,g 6l @3s,g 6l @2d,g 6l b 6 @bt,5 @e3,4 @di,6 a 6l @1y,g 6n \
      @1y,g 6n @1y,g 6n @5q,g 6n @5q,g 6t g @2d,8 k @g,4 2 5 1 c 6u j 4 @5s,5 n @ke,7 5 6u 1c a @h,4 k 0 h @k,3 @10,5 9 6x 3 @6q,8 @14,4 0 1 5 6x 2 b \
      @79,9 @h,4 7 6x 4 @3f,5 @c,3 @2y,6 9 70 @1f,g 70 @1f,g 70 @1f,g 71 b b 1 m @c,5 @ci,8 7 71 d @10,5 @cz,5 @j,6 9 71 o c 1 @p6,7 @2h,6 72 a 2 \
      @1d,5 0 @ne,4 @10,5 5 72 @22,i 72 9 @6y,g a 72 @2l,i 72 @80,i 72 10 6 @b,3 l @30,4 @dr,4 2 8 @2n,3 1d @ah,7 k @3s,4 @12,4 e 73 b 9 @36,7 @5s,4 1 \
      7 8 1 5 73 d @1l,4 0 m @69,6 @j,4 7 75 b 9 1 @56,6 @dj,6 6 1 5 75 @s3,7 g @r3,5 1 1 4 1 8 75 b 0 1 @44,6 @j,8 b 75 @24,6 l @sq,6 @1l,4 7 75 d \
      @w5,5 g @sm,6 @12,4 d 76 @2n,i 76 @1l,i 76 z @dc,4 k 0 0 h @4r,5 2 8 1 b 77 @1l,i 77 @48,i 77 b 6 @vo,7 @9i,6 4 1 a 77 @2n,i 77 @48,i 78 @2n,i \
      78 @2n,i 78 @2n,i 78 @2n,i 78 h d @g7,6 j @112,6 4 1 c 7a @jm,g 7a s @jm,5 @25,4 @6b,5 9 7b @h,g 7c 13 @m1,5 n @11h,6 @78,4 9 7c 1b @j,g b 7d \
      @fo,i 7d @f5,i 7d x @em,5 @2n,4 @3k,4 1 e 7g s @64,5 @2y,4 @23,5 a 7h 1g 3 @14f,7 @aa,8 a 7i @14t,7 @1g,6 0 1 e 7i @1h,g 7j @y,g 7k 9 @2w,6 j \
      @3f,6 4 5 1 c 7k g @j,g e 7l @12,i 7l @12,i 7m 0 @5j,6 @31,6 0 1 a 7m 6 @5h,9 @32,6 7m 7 @y,e c 7n @1f,g 7n @1f,g 7n @1f,g 7o 1c @ej,5 @1ce,4 \
      @mg,4 0 3 1 d @j,7 g @j,7 1 @j,5 @vk,h 7p b @t4,8 @r7,5 7 8 1 4 7p @ni,i 7p d @8j,6 @yl,7 @9j,4 7q 2 @3m,7 @97,6 1 4 7q @vq,g 7q @vq,g 7r @oe,i \
      7r @jn,i 7r 1e @g2,8 g @1z,4 @j,3 9 7s 10 @22,4 m @k4,4 i @66,6 7 @j,8 g @j,6 1 @j,4 1c @1x,5 i 0 k @5o,4 1 3 5 1 1 7t @4l,g 7t @4l,g 7t @4l,g \
      7t z @z9,7 i @17k,8 d @j,a @mn,6 @j,3 7u @zb,i 7u @ys,i 7u p @br,4 @2k,6 @as,4 4 7u @2l,i @j,a @2l,9 7v 9 5 @b6,7 @2l,8 4 7v @34,i 7v @mr,i 7v \
      @3n,i 7v @na,i 7v @11w,i 7w @dv,i 7w 13 @gi,6 @9b,4 @4r,6 b @j,7 g @j,7 1 @j,5 3 @9c,4 n m @j,6 @fz,4 7w 1b @1l,g d @j,7 @1l,b d 7y @wm,i 7y \
      @f3,i 7y @wm,i 7y @fm,i 7y @4r,i @j,7 @4r,c 7y @4r,i 7y @4r,i @j,7 @4r,c 7z @3p,i 7z x @fk,7 @h7,5 0 1 1 7z @2l,i 7z @16l,i 80 @6t,i 80 @13f,i \
      80 @34,i 80 @6t,i 80 12 @36,6 0 l @36,5 5 6 1 4 80 @5r,i"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block004
