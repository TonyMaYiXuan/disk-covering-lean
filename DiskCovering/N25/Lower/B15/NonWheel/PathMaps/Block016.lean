module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block016

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨2304,
    "39 ih a 0 0 n 0 @1,4 l @4,3 1 6 8 1 3 ih b 9 1 @d,4 @p,6 @j,4 5 ih a 2 0 g @j,5 m @j,4 1 7 @j,3 b b 1 @d,4 0 @p,5 @j,4 7 ih 9 b @h,5 h 0 j @j,4 2 \
      4 1 a ih e d @i,a @j,5 e ih h d 1 @13,5 i 0 f @j,3 0 3 1 c ih d 6 @3m,5 @3t,6 @36,4 7 ih g @24,g c ih 1k 0 @1e,4 i j 0 l m 0 0 3 @2,3 7 4 6 \
      @4v,3 1k 2 1 g 0 0 m l 0 j i @n,3 1 3 1 @n,4 e ii 9 @1s,5 0 j @4z,6 4 7 @j,3 a 6 0 @z,3 @1,3 f @j,4 0 3 1 9 ii 9 4 @71,7 @j,6 6 1 3 ii b 1 @d,5 \
      @7m,7 @j,3 5 ii @73,i ii @73,i ii d c @2k,5 @2r,6 @2n,4 d ii h 8 @6k,6 f @25,4 @24,4 @12,3 8 @21,5 @28,6 @1l,4 9 ii 15 b 1 @w,3 @6h,4 n @4r,4 \
      @3p,4 @j,4 m @j,a 7 @j,3 1d a @24,4 i 0 g @j,5 1 @5a,4 1j 4 1 0 g f @4q,4 j i 0 3 @5a,4 @6z,5 @7m,n 1k a @3q,4 f g @8z,4 @1a,9 d ii 1j 8 0 @9e,5 \
      @o,5 @1a,8 d ij 9 5 @6q,7 @69,8 4 ij @69,i ij j @5q,5 0 n 0 h @k,5 7 ij y @c8,4 @f,7 @h,3 a ik @aw,i ik 9 @k,6 f @b2,5 @20,4 8 ik b 0 1 @ad,6 \
      @j,8 b ik 9 3 @au,7 @hz,8 2 ik @ii,i ik @by,9 @2n,5 0 7 @j,3 9 @ge,5 0 n @56,7 @12,5 c 1 @gt,6 @j,8 8 ik @5p,i ik d 7 @21,5 @28,6 @24,4 8 ik z 1 \
      1 @32,5 k @48,5 3 5 @3p,3 13 @48,5 j m @3p,6 4 7 @j,3 12 @5t,5 n 0 g @12,5 1 @5t,4 1f @31,5 i 0 k @49,4 2 1 3 5 7 1 e il @7g,i il @7g,i il b \
      @iv,g a il @7g,i il @7g,i il @6x,i il @6x,i il @6x,i il d @5c,6 @ic,8 8 @36,3 @6x,i il @6x,7 @3p,7 4 6 @j,a @7g,b il @7g,i il @7g,l 19 @14,g a \
      im @7g,i im @7g,i im @7g,i im @7g,i im b d @9x,5 0 0 k @j,4 5 7 @12,3 9 4 @p9,5 m @j,9 @12,3 4 @iy,7 @1l,5 2 8 @36,3 d @xe,5 g @xd,5 0 1 1 4 1 e \
      im f @j,5 0 h @1l,6 2 5 @j,3 @xx,i im h @da,7 g @qf,4 @1l,4 a im f @xx,6 @i,5 @j,5 @12,3 @j,6 @25,6 @24,4 @j,4 @24,6 h @rd,5 2 8 1 a in @fd,i in \
      @7e,i in @7e,i in @7e,i in @eu,i in b 3 @y8,7 @12,5 @j,3 7 in @eu,i in @13q,i in @fd,i in @fd,i in @fd,i @j,8 @fd,b in z @tm,6 0 h @17y,9 in \
      @es,i io @6v,i io @6v,i io @6v,i io a @d7,g 7 io @co,i io @co,i io @6v,i io @c5,i @j,3 @c5,g io 1j @f,3 g h @he,4 m n @jh,4 2 5 @h0,4 io 1i \
      @15,4 h @la,5 @n,3 2 8 3 @n,4 2 ip @1al,i ip a 5 1 @j,6 @1a2,5 3 6 @12,4 @1al,g 4 ip h @5i,6 0 i @k,4 @12,4 e @j,3 @5i,g ip @1a2,i ip 1j 9 1 \
      @176,5 f @17f,4 @1fk,8 4 ip 1i @16,4 i h @n,8 2 0 7 3 @1a,4 1i @15m,4 l m @n,3 h @198,4 @n,6 9 ip 1j 7 0 0 k @18n,4 @n,8 6 3 5 @33,3 1i @45,4 \
      @197,4 @t,4 @198,5 @n,3 e ip @1b5,m ip 1j c 0 0 n @n,3 @1a,7 3 3 5 @cm,4 ip 1i 3 1 0 0 f n @1a,8 3 4 6 @n,7 @63,4 j @dt,4 f @n,9 4 ip 1j 2 @9j,5 \
      @n,8 2 3 @n,4 @6e,3 e 1 @5l,4 @1ex,4 @n,4 7 1 3 @54,5 1i @83,4 l k @n,8 @4h,6 c"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block016
