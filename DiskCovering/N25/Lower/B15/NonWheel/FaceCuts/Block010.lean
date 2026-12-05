module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Block010

open _root_.DiskCovering

private def payload : CompactData.Payload := ⟨8511,
    "1c dc a 1 4 1 0 1 3 e 6 0 6 c 3 5 6 0 c d 0 0 d e 0 @m,4 2 @m,h 0 0 2 8 @q,3 1 @q,j 1 2 4 0 2 3 5 0 2 4 5 1 6 1 3 4 5 3 a 0 a b 0 0 b 0 2 8 @u,3 \
      @x,4 0 @x,3 0 0 3 4 6 0 5 7 8 dd f 1 5 @3d,7 5 6 1 1 4 5 7 5 c @2v,a 1 7 @u,4 @2v,5 @u,j @2a,4 6 7 @4,3 8 1 5 @3x,7 @12,i @41,4 1 3 4 1 4 @x,3 4 \
      1 8 0 8 9 0 0 9 0 3 7 @3y,5 @m,5 5 @m,h 6 1 3 5 6 @55,o 5 6 8 @55,4 0 6 7 8 de e @8m,a 7 0 0 7 d 3 @7,3 @55,8 @8q,9 @q,c @5r,5 8 c 4 0 3 4 1 \
      @2t,c c 0 @5n,9 @9k,9 @2a,d 1 2 @5f,19 0 4 5 7 @4q,c df a 1 6 @4q,c 8 0 @1c,6 a 0 0 a e 2 8 @t,4 @39,a @t,f @a1,8 1 6 @4a,c @11,g @4h,4 5 @4h,c \
      @p,4 @8s,7 @p,5 @4k,9 @p,b 0 @fv,4 5 7 8 dg d @4f,e b 2 6 @7o,5 @hy,8 @4f,d @t,f @eg,d @4j,d @15,g @4j,4 6 @4j,g @df,b @t,5 @4n,d @e8,c @4r,5 \
      @9e,a dh c @9e,t @eb,5 @9i,w @9e,1m @o4,4 @o0,7 9 @p,e @iv,7 1 5 @t,3 @gv,5 @jk,n di o @op,9 @3i,7 1 @5z,4 0 0 e 0 1 @q,j 8 @q,f @o9,h @q,e 6 \
      @q,k @26,8 6 7 @26,7 @rl,d @30,l @r9,m @q,e @30,g @26,d @30,b 2 @tj,a @6q,k @q,g @3q,a @uz,n @q,e @3q,f @26,e @3q,a @wf,t @d2,9 @vx,o @wq,11 dj \
      g @ii,m d 2 @wt,a @ii,l @x,7 1 d @x0,7 4 5 @2c,4 @nw,6 @5i,a @3z,c @hs,b @xy,6 @yo,e @5k,a @q,3 c @2e,17 @1k,c @10y,p @2a,18 @1k,d @om,l @7y,8 \
      @12h,p @1cn,5 @11z,4 4 6 @123,9 dk q @n9,3m 1 d @ud,m 1 0 1 7 a 2 @1gs,7 @175,4 0 1 4 5 6 5 b @121,d c @1o,16 @3y,d @1dj,4 @y,7 @ed,a @qz,6v \
      @18z,s @fp,5 @1rf,4 @18e,b dl @1ho,j c 2 @1v7,a @po,h @t,b @186,m @x,c @1d1,w @42,e 7 8 dm c @hh,q @1vl,i @u,e @av,b @u,i @yy,12 @200,o @zr,t \
      @96,4 dn h @nb,1h @ml,38 @l9,1f @9o,i @j3,12 @id,15 @2al,z @j2,6 do e @a0,f 6 @a0,o @62,q @1g,g @2c1,q @6s,f @1k,e @2cj,w @6s,1v 7 8 dp @26l,5 \
      @pq,2j 0 2 3 @2lf,6 3 5 6 dq k @170,1x 5 @196,h @q,9 @17q,9 @14i,b 0 3 9 3 3 4 @14i,d @13s,1o @3i,d @q,e @14i,l @132,1o @30,c @q,f @13s,g @a0,8 \
      @dy,x dr 9 @f,3 @b,3 @f,4 @2xk,5 @18r,6 @23j,6 3 @m,3 @xf,5 @wk,4 @cd,4 4 @11a,6 5 7 8 ds @1k,7 1 7 @1o,8 @12,c @xt,x dt @i,4 @1r,9 @go,5 @1ql,d \
      a 2 5 @2sc,9 @3i,c 5 6 8 du a @1n,4 @iw,5 @vu,f @1n,a @43,j @rb,c dv @3i,7 @12,o 7 8 dw f @67,g @7v,m @m,5 @1v5,9 @8h,g @25l,2k 1 4 @1yj,c @3e,8 \
      dx g @9k,d @235,q @21l,q 5 0 c d 1 @b4,e @j6,4 6 d @q,m 6 @q,4 @7w,25 @6a,u dy @be,5 @e7,e 7 @2j,7 @zg,8 @c3,1o @1qp,1c @4m,m dz b @nr,16 \
      @1pu,19 e0 @lt,4 @73,12 @2o,15 @1e7,15 e1 @or,5 @tp,14 @162,a 1 4 @wy,7 @16,d e2 @5n,6 @13w,l @po,i @y8,13 @2z,4 @da,i @3l,m e3 6 @mh,7 @x,3 \
      @4t,7 @2jj,7 e4 @6h,4 @q,6 @3fh,7 @1xq,9 @3n2,x e5 @e3,4 @1o,5 @bq,4 @81,a @4k,9 0 0 4 8 @ba,5 @hz,b @t,f @40,a @2nn,e 1 6 @2qo,i @1h,9 e6 \
      @3d,3c e7 @3pd,6 @13i,d @24,4 @i8,a @42,1v @10y,6 4 b @dy,k @10y,7 @t,q 4 @t,p @ce,c @6d,t e8 9 @5k,x @8t,9 @q8,8 4 @4,5 7 @2k,4 e9 @4f8,6 @84,d \
      a 3 @11i,4 @hq,a @6b,2r ea g @4ad,8 1 5 6 7 6 @2jx,e @4ad,7 @q,g @40y,b @49r,7 @y,f @2jx,c @4eo,i @m,3 4 @m,k @24n,e e 5 3 1 2 @m,4 @2c1,d @m,5 \
      @nx,c eb f @4fp,1c @5c,k @4f3,n @58,13 @m4,8 @vf,5 7 6 d @4q,d @1i8,6 6 7 8 ec @a2,1h @gw,e 5 2 @2b,6 @327,9 @mg,c @t,g @bg,t @4uv,9 @ag,1f \
      @lz,e @3b,f ed f @3u8,1q @6t,1r @3pq,w @6w,8 @c4,y @6e,t ee h @ct,m @cp,3f @to,1m @eb,4 @34u,5 @t,9 5 2 @eb,5 @ex,i @eb,11 ef @1z4,5 @5dr,19 \
      @7x,t @5ek,x @128,8 @5m,7 @jx,j @5m,k 7 8 eg @h,3 @1ep,k @bi,18 @3iy,z @o3,28 eh e @4z,1z @1zc,11 @gk,3q ei @5ck,f @39l,1f @8e,t @404,1z @hu,1c \
      ej c @1l2,g @24v,4 4 a @25n,7 @br,44 ek @mt,4 @2yy,2j @2mg,u el @b5,4 @2gi,v @2q9,1r @9b,1m @57,u em @2rn,2g en @2m0,j @g9,b @2rg,1f @72,1p"⟩

@[no_expose] def rows : List FaceCircuit.RowEntry := Codec.decodeRows payload

theorem actual_check : ((fun xs : List FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.FaceCuts.Block010
