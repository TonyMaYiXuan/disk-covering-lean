module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block006

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨2977,
    "4g 9h d c 0 @1,3 g j @6,4 0 1 1 4 1 d 9h 18 @c,5 0 @j,3 m n 0 1 4 7 1 4 9h u a 1 @i,3 i @4,3 n @13,4 9 9i s @z,5 @h,4 m @1k,5 9j 9 b @i,5 h 0 k \
      @g,4 2 5 1 a 9j g @j,g c 9j w d @1k,8 l @k,4 e 9j 10 6 @8,3 l @2e,4 h @10,4 8 1 5 9j 1a @z,7 l @2j,4 1 6 7 1 1 9k 9 @42,8 @31,5 4 7 1 e 9k b 0 1 \
      f @3o,9 1 0 3 1 b @j,4 g @j,a 1 @j,d @68,4 @66,4 b 9k @g,6 @24,b 1 9k @78,6 f @1j,4 @24,6 d @j,7 g @j,7 1 @j,b @8a,b 9k m @j,3 @7l,4 @13,7 8 9k \
      13 3 @88,4 n m @6r,6 7 8 1 4 9l x @34,6 @i,3 @8a,6 9l @10,j z 7 @j,3 i @l,5 @j,6 8 9m @6r,i 9m @56,i 9m @56,i @j,7 @56,c @j,8 @56,b 9m @56,g 9m \
      12 @46,6 0 l @46,5 5 6 1 4 9m 14 @10,e a 9n 9 @45,6 f @ac,9 8 9n b 6 @v,7 @b1,4 @j,4 @12,9 g @av,9 @12,b @5f,4 @j,4 @12,b @be,8 @12,5 @4j,6 \
      @12,6 4 @12,3 h d @46,4 @3n,4 f @2n,6 c @j,b g @24,6 @j,a j @j,6 4 1 c 9o @8v,7 k @h4,6 5 6 1 e 9o @6r,g 9o @6r,i 9o @6r,g 9p @20,i 9p 9 @1j,5 \
      @h,3 @1j,9 9p @be,7 @12,a 1 9q 0 @12,6 @l,4 @by,5 9q 0 @l7,6 @h,8 c 9q @l6,4 @g,9 0 @1f,3 7 @y,e e 9q @ev,i 9r @2f,g 9r @2f,g 9r @2f,g 9r @2f,g \
      9r @2f,8 f @4u,5 0 6 1 8 9s @ni,i @j,4 @ni,f 9s 9 @2k,6 n @q4,4 @q5,6 9s @ht,i @j,7 @ht,c 9s @u7,g 9t @u7,g 9u @u7,i 9u @u7,i 9u @u7,g 9u @u7,i \
      9u @u7,i 9v @66,i @j,4 @66,f 9v @66,i 9v @66,i @j,7 @66,c 9v @gp,g 9w @66,g 9w @cp,i 9x @32,i 9x @32,i 9x @2j,g 9x @ip,g 9y @pg,i 9y @pg,i @12,8 \
      @pg,b @12,a @pg,9 9y @oe,i @j,b @oe,8 9z @56,i 9z @4n,g 9z 12 @1h,7 k @mv,9 9z @192,i 9z @5p,g 9z 19 @1j,g 1 a0 @22,i a0 13 @5p,5 m @5p,8 7 1 8 \
      a0 @1l,j 1b @12,g a a0 1f 6 @pw,6 @57,5 2 2 8 5 6 1 5 a1 k @gk,8 @n5,7 a1 r @g,c 0 1 1 a1 v @y,e e a1 @cv,i a2 @1y,g a2 @1y,g a2 @1y,g a2 @p3,i \
      a2 z @9n,4 @w,3 n @9n,9 a3 @16w,i a3 @jz,i @j,4 @jz,f a3 @br,i a3 b 3 @d,5 @p2,7 @j,3 7 a3 @190,i a3 @hz,i @j,7 @l1,c a3 @cv,i a3 @rq,g a5 @r9,9 \
      @15w,5 2 4 1 a @j,a @rs,9 a5 @rs,9 @12,8 c @j,a @sb,9 a5 @sb,g a5 @sb,i a5 @sb,i a6 @8v,i a6 @8v,i @j,4 @8v,f a6 @7t,i a6 @7t,i @j,7 @7t,c a6 \
      @7t,i a7 @sw,g a8 @bg,i a8 @bg,i a8 @34,i @j,7 @34,c a8 @n9,g a9 @sf,i @j,a @rw,9 a9 @bg,i a9 @9u,7 @j6,7 3 5 1 1 a9 e @k,5 @11,6 @12,5 e a9 f \
      @js,c @12,4 e a9 @u0,i @j,b @u0,8 a9 @dk,i a9 h @j,6 @25,6 @24,4 c a9 @ck,8 @1tb,5 1 5 7 @3p,3 1j @1i,4 i @1tu,5 n 0 3 2 8 3 5 @n,3 5 a9 1k 2 \
      @8i,4 j @m,5 @n,3 4 2 8 @n,4 aa @9o,i aa @9o,i aa 13 @2v,6 j @ge,6 3 4 1 e aa @c9,i aa @9o,g aa 1b @1j,g 1 ab @gy,i ab @gy,i @j,4 @gy,f ab @4p,i \
      ab @4p,i"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block006
