module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block011

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨2947,
    "4g dk d c 0 @1,3 f i @6,4 0 1 0 3 1 d @j,7 g @j,7 1 @j,5 6 @c,4 l n @j,6 6 8 1 7 dk 15 b 1 0 l 0 j @g,3 @m,3 1 4 6 1 3 @j,5 m @j,a 7 @j,3 19 9 \
      @1e,4 n @26,6 @24,4 a dl @i,5 0 0 j 0 m @j,4 4 7 1 e dl a 0 0 f @l,5 l @3p,5 6 1 3 dl b 9 1 @d,4 @p,6 @j,4 5 dl g @1l,g 1 dl @48,7 @1p,6 @12,4 7 \
      dl 17 @12,8 0 m n @3p,6 dm @36,i dm a 6 0 @68,6 @2n,6 3 1 9 dm b 0 1 @20,6 @4r,5 @j,3 b @12,a @3f,4 @5a,4 @12,5 @3s,6 @5t,8 b dm @48,i dm @9i,i \
      @j,7 @9i,c dn @48,i dn @48,i dn a 2 @3j,5 0 @12,6 1 7 1 5 dn b b 1 @d,4 @48,8 7 1 7 dn @3p,i dn @3p,i @j,7 @3p,d d 8 @2k,5 @1s,6 @24,4 9 dn \
      @d7,i @j,5 @d7,e dn 1d a 1 @7b,5 g @j,5 @7x,4 do @5t,i do @5t,i do @a1,i do @5a,i do @5a,i do @d7,i dp @36,i dp @fu,i @j,4 k @j,5 @jl,4 1 5 8 \
      @j,3 @36,i dp @gd,i @j,7 k @l4,7 5 8 @j,3 q @3p,9 @6w,5 3 dq 9 @3o,6 f @5r,9 8 dq @34,i dq @5r,i dq @2l,i dq @2l,g dr t @89,8 @5v,5 1 1 dr 11 \
      @8,4 h @h,7 1 2 3 1 e dr 1a @o4,7 h @14,4 @j,4 a ds l 7 0 0 k @3j,6 @13,4 3 ds j 4 @bx,4 @h,3 @48,5 1 5 ds 1c @ce,7 h @2x,5 2 3 1 9 dt b 7 1 \
      @3d,4 @h5,7 @9r,4 dt 9 @1j,6 @e2,6 @j,4 5 dt 9 d @43,7 @3l,5 3 6 1 c dt g @j,g e dt u @dd,9 @ja,6 du @42,g du @42,g du @42,i dv @1h,g dv @1h,g \
      dv @1h,i dx @5j,i dx @5j,i dx @5j,i dx @5j,i dx @5j,g dy @a4,i dz @bn,g dz @bn,i dz @1j,i e0 @56,i e1 @22,g e1 @22,i e1 @22,i e3 j @54,6 h @7p,7 \
      c e3 t @h,5 h @8s,5 @h,3 e e3 1c 7 @73,6 @1j,4 0 1 7 8 1 8 e4 w @h6,9 @62,6 e4 11 2 1 0 0 n @d,3 @84,5 7 8 1 3 e4 1a 8 @4j,4 @4h,4 @n,3 @j,4 7 \
      e5 i @12,5 @1l,6 @85,4 e5 j @u7,5 @2i,6 @11,4 e6 @2h,g e6 @2h,i e6 @2h,i e7 @2h,g e7 @2h,g e7 n c @ei,7 @y,6 a e8 v @2y,8 @8f,7 e9 @1w,g e9 \
      @1w,g e9 w @ad,5 @f,4 @pm,5 9 ea @wc,i @j,4 @15u,f ea @ql,i @j,7 @11m,c ea 10 @3j,6 l @1m,5 @g0,4 3 ea @34,g ec @34,i @j,4 @34,f ec @34,i @j,7 \
      @34,c ec @34,i ec @dl,i ee 9 5 @1f,5 m @17w,9 4 ee @2n,i @j,7 @2n,c ee l @a8,6 @8r,5 @k,3 8 ee y b @98,a @ap,4 ef @1a,5 @f,4 @ap,6 e ef @1f,g ef \
      @1f,g eg @74,i @j,4 @74,f eg @4h,i @j,7 @4h,c eg @da,g eg @7l,i eh @72,i eh @2l,i @j,7 @2l,c eh @2l,g eh @5n,g ei @72,g ei @1f,g ei @1f,g ej \
      @3y,i ej @3y,i @j,7 @3y,c ej @2j,g ej @gp,g ek 10 @f,6 @on,6 @1e1,5 ek @7j,i el @3l,i el b @1nj,g 6 el @24,i el @5n,g em @wr,i em @10,g en @32,i \
      en @32,i en @32,i en @66,g eo @22,i eo @22,i eo @hr,g eo @2j,i ep @1a,4 @1k,4 @1i8,6 1 b ep m @uv,7 @a7,7 8 ep 14 @y,e d ep 12 3 @9,4 k @1o5,4 \
      @np,6 2 ep 13 3 @4h,4 n m @11,5 @j,4 4 eq @ka,i eq 9 @1k1,5 @7n,7 1 2 8 1 5 eq @dr,i"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block011
