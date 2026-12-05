module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Block005

open _root_.DiskCovering

private def payload : CompactData.Payload := ⟨8011,
    "1a 6o e 0 0 1 3 0 0 2 @4,4 8 1 3 1 0 6 7 8 0 0 0 7 3 @i,3 @a,3 @i,5 8 @i,c 0 1 @8,3 1 2 4 0 2 4 5 1 6 1 3 4 6 4 b 0 b c 0 0 c d 0 0 d e 0 0 @3,3 \
      0 0 4 2 2 1 5 1 4 5 7 6 d @l,a 5 2 2 0 5 6 0 @p,4 6 @p,n 5 @p,l @4,3 @4c,4 6 7 @3u,d 6p g @58,1m 3 @4,4 @5c,v @t,3 5 @65,23 4 @65,4 7 @p,b @46,5 \
      @62,l 6r d 0 0 1 7 0 0 6 @4,4 8 1 5 1 1 2 4 e 6 0 5 6 1 @1w,4 5 c @3z,8 1 4 1 @5i,4 8 0 8 9 0 0 9 0 3 @6b,5 @m,5 4 @m,k 3 @m,i 0 3 4 6 1 6 1 4 5 \
      6 3 a 0 a b 0 0 b 0 2 @p,6 1 2 @9m,6 4 5 7 @4l,4 0 5 7 8 @9s,4 6s @4b,e 4 @4b,7 @f,4 7 d 3 @7,3 @47,21 @3e,5 4 6 @3i,4 @3m,6 6 7 8 6t d 1 5 1 0 \
      1 7 a 2 0 1 2 1 @2u,c a @ai,4 @q,b @2c,a @q,f @32,b a 0 @5k,u @3q,5 3 5 @3u,4 @3y,6 @3u,b 6u @7c,5 1 6 1 0 2 8 b 3 0 3 4 @8a,4 @ix,4 0 0 6 a 2 6 \
      @98,5 @2l,h c @2h,4 @cc,a 1 3 @m,h @37,8 @b8,19 6w @ll,4 7 1 4 @3w,6 @1l,5 9 @66,5 a b 0 1 5 0 b c 1 @4m,e @g5,7 @70,l 8 0 0 8 e 3 7 @m,5 @4f,6 \
      @m,d 3 @ac,8 @cg,9 @i,3 @9e,6 @cy,e 2 @i,b @54,4 @m,5 6 2 9 @dg,b @5q,4 @dg,a @5q,9 6x f @gy,6 @6s,4 @4i,7 6 @4i,g @ce,7 a e 2 @t,5 @4p,e @t,c 5 \
      @f8,e 0 a @97,7 @p,4 @eh,d @p,9 @sz,4 @5a,5 @p,f @4v,5 @mm,4 @sa,4 @be,5 @ba,v 6y @5k,5 @ao,z @rj,q @q,3 @63,5 @s9,1p @gj,1h 6z @59,6 @gj,5 c \
      @gj,6 @1l,7 c @mt,v @ft,e @sz,1g @on,b @sh,h 70 b @ex,8 @et,3x @te,a 7 8 71 f @8n,4 @vk,4 @1h,e @ps,8 @to,a b @6d,4 @kk,l b 2 6 @19z,c @5r,e \
      @t,i @5r,f @dc,b @t,4 @5v,e @e5,c @yo,i @e9,9 72 @12i,f @11s,d @68,l @ev,1g @12a,s 73 a @ye,c 0 3 9 3 4 5 @ye,9 @xg,17 @1k9,4 @1pp,5 @wo,6 @w2,f \
      @wo,o @3s,6 74 9 @qs,6 @32,g d 2 @5x,6 @pt,8 @p,g @38,1o 75 i @6w,r @3u,f @1rn,7 e 0 1 @3v,g @q,e @1g,f @1nx,4 @1g,m @q,b @wk,q @26,d @1q3,6 \
      @26,c @y0,q @1g,h @88,u @1p9,19 76 c @xe,q @to,m @cl,8 @to,l @cp,11 @1pj,k 77 i @m7,8 @4i,5 @cf,9 @sf,m @cx,61 @10y,6 @1on,9 @cb,e @10y,d @cf,6 \
      78 @8n,o @81,1h 0 8 9 1 @g,7 @ok,8 @3z,5 @8r,1i @26,7 @g,4 @26,u @8r,i @81,q @2e,6 @o,6 @2e,d @104,o 79 @100,b c 3 0 3 a @82,4 @kh,21 0 @26,4 \
      @bc,5 @32,6 7a b @25c,15 @2mq,5 1 @y,3 @1is,8 @18n,b 7b @1mw,6 @1z,9 7 2 4 @1hs,e @1z,i @1r0,2p 7c @1r0,z @3x,1o @251,k 7d d @78,4 @kf,a @7c,f \
      @d2,a @p,5 @1k2,8 @9t,h @1io,q 7e @5x,b @186,h 6 @lo,e @3n,d @t,5 @hx,b @4g,e @3e,8 @148,22 1 6 @l1,e @34,d 7f @bf,r @5i,2s @cb,g @4t,t 7g \
      @1yh,9 @162,o @at,2f @124,1c @5i,t 7h @5i,o d @3ae,6 @wr,d @36,9 c @y2,4 @j5,5 @t5,a @3i5,a @6k,22 @kz,o @5v,t 7i b @ar,1f @9y,1n 7 8 7j @91,7 b \
      @26s,6 @326,a @rc,e @s1,4 c 2 @mk,4 @7z,3g 7k @18p,r @2p,j @17b,d 7l c @3ti,4 @fi,a @1o,4 @22,1c @4r,e 7m b @2g9,9 @2a,5 8 2 4 @106,9 @187,5 \
      @2h,4 @l,b @14a,o @1a6,k 7n f @2k,1i @1i,4 @bl,i 8 2 4 @p,5 @9k,h @1u,4 @bd,14 5 @bd,k 8 2 4 7o g @g2,5 3 e @45g,5 @1uz,a @bv,9 @q,h @3ng,16 \
      @1n,i @3o2,1f @1cm,k 7p @1x1,6 @51,18 @3nz,12 @4y,r @3ol,3q 7q @3ol,4f @1hq,5 4 @3ol,j 3 4 @1q,4 4 5 7 @4ih,4 @t,j @6d,c 7r @db,1e @2jp,b @3m,8 \
      @41w,15 @fh,j @4jd,1w @jl,s 7s @4xr,4 @4i6,y @3pt,2j 7t @3pt,46 @g1,7 @f8,m @g1,v 7 8 7u @ft,n @3rt,r @gb,t @3sf,j @fl,m @3t1,3f @8i,t @1ax,g 7v \
      @1ax,a @3tq,13 1 @1g9,4 1 @1cd,c @o2,7 @1rg,7 @1vv,6 @3n,8 @49x,1i @iw,s 7w @1md,6 @19w,h 9 2 @3v9,35 7x b @2mk,5 3 e 5 @1df,6 @3uk,g @4o,8 @x,o \
      @fa,5 @t,p @3xo,o @4y,1o 7y k @1jx,1u @a1,c @3lh,2w @13q,1c @3dc,1o @2ok,15 7z d @99,8 @7p,7 @e0,c @99,7 @q,e @5k,8 @m,f @3ec,s @3y0,1e"⟩

@[no_expose] def rows : List FaceCircuit.RowEntry := Codec.decodeRows payload

theorem actual_check : ((fun xs : List FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.FaceCuts.Block005
