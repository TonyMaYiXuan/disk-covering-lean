module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block015

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨3099,
    "4g hx d 7 0 @1,3 l f @6,4 0 1 0 6 1 8 hx g a @d,5 g 0 j @j,4 1 4 1 b hx 1j 4 0 0 j k 0 0 m 0 g h 0 3 1 7 2 4 5 7 1 9 hx 1j d 1 0 l @n,3 i 0 f n 0 \
      3 0 3 3 5 6 8 1 8 hy i 2 1 0 0 n 0 0 @1t,5 0 1 3 hz 9 d @2a,5 i 0 l @g,5 6 1 c hz g @j,g e hz 10 8 @b,3 m 0 f @m,4 0 1 @2v,4 hz 11 @22,5 m @22,6 \
      1 7 8 1 3 i0 @2l,g i0 n c @g,6 @h,7 a i1 9 @y,4 0 0 l @1h,6 4 6 1 3 i1 9 b @32,5 h @j,6 2 4 @12,3 e @3l,5 @i,6 @j,5 e i1 h @44,6 @j,3 l @1l,6 e \
      i1 g @1l,g c i1 z 4 @30,6 m @8k,4 1 0 7 @2n,3 1i 8 1 @j,3 i 0 f 0 m l @7c,4 0 7 4 6 1 7 i2 k @27,b 0 0 1 e i2 k @4a,c 0 1 3 i2 z @6r,4 @u,3 f i \
      @24,5 3 @1h,3 z 9 @24,4 0 0 g m @am,5 7 1 a i3 @6r,g i4 @6a,i i4 @9v,9 @39,4 1 3 5 1 c i4 @6a,i i4 @ae,9 @12,8 e i4 @6t,i i4 @6t,i i4 @ax,6 @y,3 \
      @j,5 6 8 @36,3 @7c,i i4 @7c,m @n,3 @4t,4 @d6,4 i j @n,9 9 i4 1k 4 @dl,4 k l 0 n f 0 @fy,9 7 i4 1j 2 0 @14,4 0 @o,5 @n,3 4 6 @n,4 i5 0 @6s,6 \
      @79,9 i5 @2d,4 @f,8 @9q,4 i5 c 5 @y,7 @l,5 1 c i6 9 @d,8 @97,5 4 7 1 e i6 a 6 @38,4 @1,3 @51,6 3 1 9 i6 b 0 1 @la,6 @as,8 b i6 9 @63,4 @i4,7 \
      @63,6 i6 b 1 @d,5 @l,4 @j,6 5 i6 d c @21,5 @28,6 @1l,4 d i6 15 b 1 @x,3 @43,4 n @36,6 3 i6 1f @d,3 g @aa,5 m 0 0 2 1 3 5 @3r,4 1d a @4r,4 i @p,3 \
      @14,4 1 @3r,4 1c @j,5 j 0 h @j,5 2 4 1 9 i7 @3r,i i7 @3r,i i7 b 7 1 @h5,6 @j,5 5 @12,4 9 4 @7e,5 m @dj,6 @j,3 @12,3 d 1 @md,5 0 h @d0,5 8 @2n,4 \
      @pi,h i7 @pi,i i7 d @su,5 n @1j,4 @1l,6 b i8 @9k,i i8 d @b2,5 m g @12,6 1 7 1 9 i8 o @g6,4 @38,6 @gq,4 3 i8 o c 1 @b,5 @7y,7 5 i9 @20,i i9 9 \
      @k,6 f @b1,9 8 i9 @bk,i i9 a @2h,b @i6,6 i9 b 9 1 @2j,9 @j,5 @2n,3 @8v,h i9 @8v,i i9 @cm,i i9 @104,6 @k8,5 @12,6 8 i9 12 @48,5 n 0 g @3p,5 1 \
      @48,4 @do,i i9 @do,k ia @4t,i ia @4t,i ia @4t,i ia @4t,i ia @do,i @1l,3 @do,g ia b 4 @di,5 @2n,7 2 8 1 8 ia @do,i ia @do,i ia @6x,i ia @e7,i ia \
      1f 9 @33,4 n @6i,5 @6e,4 7 8 1 8 ib @cs,i ib @cs,i ib b @ov,g a ib @7z,i ib @7z,i ib a 2 0 @gs,6 @106,8 5 ib @c9,i ib h @118,4 @as,5 m @12,6 8 \
      ib @c9,i ib @c9,4 @117,6 @c9,5 6 @36,3 @c9,k ib 19 @1n,g a ib 1a @j,7 @10b,5 @18o,5 ib 1i e 1 0 @z3,4 j 0 h g @1ej,6 4 6 @3v,3 1k 2 1 g @o,6 i 0 \
      @n,3 @p,3 @n,3 e ib 1l 6 @1m,4 l @1fs,5 @1a,9 e ib 1k b @3d,4 @k,3 @1gl,4 @1gg,8 e ib 1j 8 @18,5 @4b,4 j @1x,9 d ic @9l,i ic @9l,i ic @9l,i ic \
      @9l,i ic @gi,i ic @a4,i ic @h1,i ic d @fz,5 g @133,6 @1ly,4 e ic h d @an,6 @16p,4 @3p,5 c ic h @ew,7 @1n1,5 @12,4 a ic f @19a,6 @1nj,a @12,4 \
      @c8,g ic 1k @5n,5 i j @74,5 @184,8 3 ic @9j,m ic @9j,m ic 1j d 0 0 f g @1cs,5 m @1v,4 1 @n,4 3 id @j0,i id @1s7,i id l @j,3 k @90,8 0 @1j,3 j \
      @79,6 n @79,5 0 1 5 ie @pt,9 @9u,5 0 6 @j,3 9 @1to,g 9 ie @9u,i ie @9b,i ie @1j4,i ie @1il,i ie @4n,i ie @9b,i ie 12 @uk,5 k @1i2,b ie 13 @36,5 \
      f @36,7 @uk,4 ie 13 @ch,6 @2n,7 1 3 @1l,3 1b @j,g e ie @rx,4 l @rx,b @1y9,4 ie 1f a @x6,6 @lj,5 2 0 7 @1bi,4 if @9i,i if @14r,i if @ie,i if \
      @ie,i if @zy,i if @zy,i if @si,i if d 6 @2k,5 @2r,6 @24,4 7 if h @1p1,4 @14,4 @gt,5 0 7 @j,3 @14r,i ig @5a,i ig @no,i ig @5a,i ig @5a,i ig @n5,i \
      ig b b 1 @d,4 @bs,4 @j,6 7 ig @5a,i ig @5a,i ig @x9,i @j,5 @5a,f @x7,i ig @mi,m ig @ur,m ih @6k,i"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block015
