module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block002

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨2969,
    "4g 3h m c 0 0 n 0 0 0 i @4,3 0 0 1 8 3j 9 9 @a,5 f @i,5 1 0 3 @j,3 b 6 @v,7 f @j,7 a 3j d c @g,5 @1i,7 @j,3 d 3k @1l,i 3k @1l,i @12,8 g @12,6 1 \
      @12,d g @j,7 a 3k h d 1 @i,5 i @1m,4 @1l,4 c @j,b g @12,6 c 3k 1j 9 1 0 j i @1k,4 m l 0 3 @j,3 7 4 6 1 4 3l @5v,g 3l 12 @1l,7 k l @g,4 5 6 1 e \
      3l 16 @j,5 0 j 0 0 m n 0 1 4 7 1 2 3l 18 @j,g 4 3l 14 @22,e a 3p v d @23,8 @h,5 e 3p z 7 1 @v,5 f @2j,5 0 6 1 8 3q @69,6 0 j 0 m @j,4 4 7 1 e 3q \
      b 0 1 @76,4 @21,6 @5r,4 b @j,4 @6n,4 @j,7 1 @j,4 @9g,i @j,7 g @j,7 1 @j,4 @4n,i 3q u a @7v,4 @11,4 @4t,4 1 9 3t @3n,i 3t @3n,i @j,4 @3n,f 3t \
      @3n,i @j,7 @3n,c 3t @3n,i 3v @12,i 3v @8t,g 3w @em,i @j,a @e3,9 3w @e3,i @j,b @e3,8 3w @e3,m 3x @6x,i 3x @dm,i 3x @5c,i 3x @4t,g 3y 13 @36,6 j 0 \
      @d5,5 3 4 1 e 3z @2l,i 3z @9i,i @j,4 @9i,f 3z @9i,i @j,7 @8g,c 3z @46,i 3z @d5,g 41 @1j,i 41 @10,g 42 a @9z,g @j,b @9z,8 9 42 @9z,i @j,b @9z,8 \
      42 1c 8 @h,4 m @q7,6 1 1 7 @1l,3 @ai,m 42 1i 3 1 @k,3 f 0 l @t,4 3 0 6 1 3 @n,3 2 @n,3 @92,8 f g @n,9 @1a,7 f n @1a,8 @l,3 6 8 @1a,d n f @n,9 \
      @2k,8 @1a,8 @1v,4 @1a,g g @n,9 4 43 @br,i 43 @br,i 43 @ev,i 43 @ap,i 43 @9p,g 44 @9p,i 44 @2l,i 49 @ec,9 j @a8,5 4 @j,3 @ca,7 @h,4 @j,6 d 49 o \
      @b,4 h @h,5 n @k,3 7 49 x @32,5 @k,4 @32,6 4a 9 @vj,8 @hx,6 6 1 c 4a g @j,g e 4a 1h @3i,8 l m n 0 2 3 6 7 8 1 2 4a 1g @2d,4 @2l,4 @7a,5 @j,3 7 \
      4b s @1n,5 @k,4 @1o,5 e 4c @13g,9 @4n,8 8 4c b 6 @d,5 @fe,8 4 1 a 4c w b @45,7 @z9,5 1 c 4c 1a @20,7 k @20,4 @11r,5 4d n 4 @6k,6 @55,5 0 1 2 4d \
      k 7 @60,7 @68,5 1 6 4d @64,g 4e @64,i 4e @64,i 4e z @dg,4 @b6,6 @5j,6 2 4e 13 @2j,5 @h,3 @2j,4 @j,4 6 4h @24,i 4h @24,i 4h @24,i 4h @24,j 1b \
      @j,g 8 4i @66,g 4i @66,g 4i p @cr,e 8 4i r @9n,5 @x,7 0 1 a 4k @9i,6 0 @uo,6 0 1 e 4k @2d,g 4k @2d,g 4k @2d,g 4k @2d,g 4l @2d,g 4l j 1 @9y,5 l \
      @2i,6 1 2 4l i @2d,4 @u,4 @2d,7 4n 9 @y,6 k @dw,6 4 5 1 2 4n @79,6 l f @6q,6 0 6 @12,3 12 @df,7 j @dv,5 4 5 1 c 4n 19 @j,g e 4n @8b,6 @1l,b 8 4o \
      0 @2n,6 @63,7 1 2 4o 0 @fy,6 @h,8 a 4o 6 @bd,6 @h3,7 1 e 4o 7 @y,e c 4o n 8 @4z,6 @50,8 4p @2d,g 4p @2d,g 4p @2d,g 4p @2d,g 4r @pf,i 4r 9 4 @h,5 \
      @ym,4 @yl,6 3 4r @py,i 4r @py,g 4r @ju,g 4s 10 @10l,4 m @sy,4 @10l,4 0 3 1 7 4t @ob,g 4u @ob,i 4u @ob,i 4u 10 @42,4 k @qb,4 @136,5 7 1 3 4u \
      @ou,g 4u @ou,i 4v @5l,i 4v @gd,g 4v z @1y,8 @sw,5 5 7 @1j,3 @5l,g 4w @lq,i 4x @b0,g 4x @62,g 4y @2y,g 4y @jb,g 4y @3f,i 4y z @cy,4 @u,3 k @110,5 \
      3 5 1 2 4z @5h,i 4z b a 1 @1f,4 @82,8 7 1 6 4z d @4j,6 @cr,6 @j,4 8 50 @3l,g 50 @3l,g 50 @3l,i 50 @3l,i 50 @ny,g 52 @2h,g 52 @2h,g 52 @2h,9 \
      @21l,9 52 @1y,g 53 @oy,g 53 @1h,i 54 @70,i"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block002
