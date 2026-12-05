module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block003

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨3033,
    "4g 54 13 7 0 @1,3 m n 0 h @7,3 1 7 8 1 6 54 12 d @j,4 h 0 j k @j,4 4 5 1 c 54 19 @j,g e 54 1h @i,4 0 i 0 0 l m n 0 2 3 6 7 8 1 2 54 1b @26,g 8 55 \
      12 4 @j,4 k 0 m g @j,4 1 7 1 3 55 @2p,i 55 @2p,i 56 z @i,6 0 k l @j,4 5 6 @j,3 @4t,6 l f @2n,6 0 6 1 6 @j,8 @36,7 6 8 @j,3 @3p,6 @12,b 8 @j,8 \
      @12,a 8 58 k b @5d,5 h 0 j @7,4 1 a 58 r @3n,8 @o,5 1 e 58 z @56,4 @e,3 @56,a 58 v @1h,e c 59 @1h,g 59 @1h,i 59 @1h,g 5a @1h,g 5a x a @a,5 @j,7 \
      1 b 5b b 0 1 @1s,4 @9s,5 0 1 1 3 @j,c @z,5 1 4 @j,3 9 @9n,5 0 m 0 @30,9 5b b 1 @d,5 @l,4 @j,6 5 5b d c @g,4 g @22,4 @24,6 d @j,8 @3k,7 1 4 @j,3 \
      o @a6,7 @1,3 n @cb,4 5b x a 1 @44,7 @g,3 0 1 9 5c @32,i 5c @32,i 5c 1g @1s,4 @20,4 @j,5 7 8 1 7 5e 9 9 @10,5 f @5p,6 0 3 1 8 5e b 6 @d,5 @l,4 \
      @j,6 a @12,8 g @6r,9 @12,b @36,6 @12,d @7a,8 @12,5 @5l,6 @12,6 4 @12,3 10 @4r,4 k @3n,4 @k,3 @4r,5 5e w @at,8 @o,3 @at,4 5e 1a @at,7 k 0 l @gv,7 \
      5f @ae,i 5f @6t,i 5f @6t,i 5f @9v,i 5f @ji,9 @12,5 5 7 @2n,3 @9e,g 5i b 0 1 @74,4 @34,7 0 3 1 b @j,4 @3n,f 5i @3n,i 5i @3n,i 5i @3n,6 f @3n,7 0 \
      3 1 d @j,7 @46,c 5i p @46,7 @1,3 @di,4 8 5i @4n,i 5i z 1 1 @u,5 k @3n,5 3 5 1 2 5j @3n,i 5j @3n,i 5j @sd,i 5k @3n,i 5k @3n,g 5k @3n,i 5k @3n,i \
      5k r @e1,5 @2k,6 @q7,4 5l @gm,i 5l @gm,i @12,8 @gm,b @12,a @gm,9 5l d @ek,6 @ls,7 2 4 1 e 5l h d @bx,6 i @25,4 @24,4 c @j,b @gm,5 @j,5 @2n,6 \
      @qh,6 @1l,4 a 5l f @ry,c @j,4 c 5l @h7,8 j @h7,5 4 6 @2n,3 1k @3j,5 i @i,3 m 0 0 3 1 3 1 7 @n,3 3 5l 1j d @o,3 h @ro,4 @o,3 @l,3 2 4 @n,4 5o \
      @ao,i 5o @ao,i 5o 13 @2v,6 i @ki,6 2 3 1 c 5o 1b @j,g e 5o @14o,k 5o @cb,i 5p @14o,i 5p 13 4 @75,4 g m @26,6 @38,4 5p @38,i 5p @38,i 5p @13m,i \
      @j,8 @13m,b 5r @lr,i @j,4 @lr,f 5r @7g,i 5r @7g,i 5r @lr,i @j,7 @i4,c 5r @z9,g 5r @pv,g 5s @32,i 5s @32,i 5s @z9,i 5t s @dw,7 0 @dw,4 0 1 e 5u \
      @66,i @j,4 @66,f 5u @54,i 5u @4l,g 5u @m6,i 5v @4n,i 5v @4n,i 5v @4n,i 5w @34,i @j,7 @88,c 5w @3n,g 5w @3n,i 5w @pt,g 5x @pa,i @j,a @or,9 5x \
      @o8,i @j,b @o8,8 5x @n6,i 5x @n6,m 5z i 6 1 @af,a 0 1 7 5z z @26,4 @d,3 i @h5,5 @i7,4 60 @az,i @j,4 @az,f 60 @7v,i @j,7 @7v,c 60 @7v,g 60 @g3,g \
      61 @bg,i 61 @bg,i 61 9 @6a,5 0 i @fj,6 3 6 1 c 61 g @j,g e 61 @ql,k 61 @d3,i 62 @58,i @j,7 @58,c 62 @58,g 62 @58,g 63 a @ck,g @j,b @ck,8 9 63 \
      @ck,i @j,b @ck,8 63 @ck,i 63 @56,3 @t0,6 @6a,5 0 6 1 7 @j,4 @5p,6 @j,5 6 8 @j,3 @dm,m 63 1i 3 1 @p,3 f 0 l 0 j i 0 3 0 @j,3 @n,3 2 63 1l a @1n,4 \
      f g @1d,4 @n,9 @1a,7 f n @1a,8 @l,3 6 8 @1a,9 n f @1a,7 @n,6 @2k,8 @1a,8 @1v,4 @1a,c @2k,7 @n,7 3 64 @86,i 64 @gz,i 64 @a6,g 65 @1j,i 65 @1j,i \
      65 @7l,i 66 @1dn,i 66 y @9o,8 @db,6 e"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block003
