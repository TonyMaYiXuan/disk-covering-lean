module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Block007

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨2997,
    "4g ab g 0 @1,5 j 0 m @6,3 1 4 7 1 1 ab d c @i,4 f i @p,5 1 0 3 1 d @j,7 g @j,7 1 @j,4 18 @1l,8 0 m n @1l,5 4 ab u a 1 @i,3 @11,4 n @13,4 9 ac s \
      @z,5 @h,4 @2m,5 1 ad 9 6 @i,5 n 0 h @g,4 2 8 1 5 ad b 3 @d,5 @1g,7 @j,3 7 ad @3l,i @j,7 @3l,c ad @32,g ae a 6 @e,5 0 0 f @1j,7 @j,b @6f,4 @1j,4 \
      9 ae e d @g,4 h @55,4 @34,4 4 1 e ae h d @22,4 @24,4 f @1l,6 c @j,b g @1l,6 c ae g b @i,5 @1m,6 @1l,4 c ae 1a @10,7 k @68,4 1 5 7 1 1 ae 1k 2 \
      @5r,4 j @i,3 n 0 0 3 2 4 2 8 @n,3 5 ae 1i 3 @15,4 j 0 l 0 f g 0 3 0 6 1 3 4 6 1 4 @n,b n f @n,3 @l,3 6 8 @n,e g 0 3 @18,4 @n,4 af 9 @bw,g e af b \
      0 1 @6m,4 @7c,6 @57,4 b af @9w,i af @9w,i af @e0,i af @af,i af @dh,i af @af,g ah @9c,5 @4u,4 @1j,5 3 4 1 1 ah f @k,7 @8b,6 @j,3 e ah h @8u,6 \
      @k,6 @j,4 c ai @1l,i ai @1l,i ai @1l,i aj 4 @6q,9 @1m,5 1 aj 5 @1j,8 @h,6 e aj c 3 @cf,6 @l,6 1 a aj 8 @y,e c ak 0 a @w,a @5j,4 ak k @y,8 k @y,7 \
      r @g,c 0 1 1 ak v @y,e e ak z @a2,4 @d,3 n @a2,9 al @4b,g al @4b,g al @4b,g al @4b,g am @4b,g am @2d,g am @2d,g am @1w,g an b 9 1 @d5,4 @bp,7 7 \
      8 1 5 an d @ew,5 @if,4 @j,7 7 ao @h3,4 @1,7 @n,3 1 5 ao 2 b @4d,9 @h,4 7 ao 4 8 @1x,8 @3w,6 aq a 4 @gb,g aq b d 1 @x,6 @7b,8 9 aq 9 @40,8 l @j,4 \
      3 6 1 c aq g @j,g e aq d @6h,5 @8u,5 @1l,6 b ar @42,g ar @42,g ar @42,g as b b @6j,7 @ro,6 7 1 7 as d @10,5 m @kk,6 @j,4 9 as o c 1 0 @3f,5 \
      @2h,7 at a 2 @1d,5 @wr,8 7 @j,3 @22,i at 9 @s5,8 @dw,4 1 2 5 1 a at @2l,i at @t7,9 @12,8 c at 1d @vb,7 k @39,4 @j,4 e au @b8,i au @b8,i aw b 9 1 \
      @4n,6 @xy,6 6 1 5 aw 9 @s9,6 g @ly,6 1 4 1 8 aw b 0 1 @3l,6 @j,8 b aw @24,6 l @sv,6 @1l,4 7 aw @112,7 @o2,7 1 4 1 d ax @2n,i ax @bx,i ax @bx,i \
      ax @2n,i ay @24,i ay @4r,i ay b 6 @d,5 @9i,8 4 1 a ay @24,j @4r,i az j 4 @e3,5 n @c7,6 1 5 az s @vv,5 @z,4 @vv,6 b0 @h,g b2 1c @xv,6 @55,6 @xv,5 \
      @j,7 g @j,7 @18a,4 b2 1c @1j,5 k 0 h @ej,5 2 5 1 9 b3 a @gj,8 @em,5 7 8 1 3 b3 @bg,i b3 1i @g5,4 m l @17t,4 n @14f,4 3 6 @n,3 b @n,3 @3m,4 @3a,5 \
      m @n,9 d @1a,b g n @152,4 @1a,d @41,5 m @n,9 d b4 @kn,9 @ip,6 3 b4 @l6,g b4 @l6,g b5 @ed,i b5 @93,i b5 10 2 1 @91,7 @m,3 1 4 6 1 3 b5 1e @8o,8 g \
      @2i,4 1 4 1 9 b6 @rc,i b6 @rc,i b6 @ff,i b6 @ff,i b6 @rc,i b6 10 @58,4 m @fd,4 @z9,4 0 3 @2n,3 @j,7 g @j,6 1 @j,4 1e @23,7 @7u,4 @24,5 1 b7 \
      @7r,g b7 @7r,g b7 @7r,g b7 z @rv,7 i @1l4,8 d @j,a @1l4,8 d b8 @rx,i b8 @re,i b8 o @re,4 @2k,6 @fz,4 3 b8 @2l,i @j,a @2l,9 b9 9 @ac,4 @l,4 @be,5 \
      @ac,4 b9 @34,i b9 @v1,i b9 @lv,6 0 @1kr,4 @1l,6 1 b9 h @9t,6 @k,6 @j,4 e b9 @4p,i b9 @w3,i b9 @w3,i bb @kn,i bb @kn,i bb 13 @1l5,8 @24,5 @1n9,4 \
      @j,7 g @j,7 1 @j,4 1b @12,g d @j,7 @12,b d bd @sx,i bd @jb,i bd @sx,i bd @ju,i bd @48,i @j,7 @48,c bd 15 a @67,4 @5s,4 @k,3 @6c,5 bd @4r,i @j,7 \
      @4r,c be @kd,i be @kd,i be @4r,i be x @ho,7 @1zb,5 0 1 1 be @3n,i bf @7c,i bf @109,i bf @2l,i bf @7c,i"⟩

@[no_expose] def rows : List PathTicket.Ticket := Codec.decodeTickets payload

theorem actual_check : ((fun xs : List PathTicket.Ticket => xs.all (PathTicket.Ticket.test PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.PathMaps.Block007
